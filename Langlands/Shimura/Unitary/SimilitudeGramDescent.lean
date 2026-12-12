import Langlands.Shimura.Unitary.RationalGroupScheme
import Langlands.GroupScheme.Rational.NumberFieldUnitaryAlgebraHasse
import Langlands.Shimura.Unitary.ExchangeInvolution

/-! # Gram descent for a similitude cocycle -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint Langlands.GaloisAlgebraDescent
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

universe u

variable {k A I : Type u} [Field k] [Ring A] [Algebra k A] [Fintype I]
  (b : Module.Basis I k A) (σ : AlgebraInvolution k A)

local notation "G" => groupScheme b σ
local notation "Test(" R ")" => CommAlgCat.of k R

private def changeUnit {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) : (R ⊗[k] A)ˣ →* (S ⊗[k] A)ˣ :=
  Units.map (changeCoefficients f).toMonoidHom

private theorem changeUnit_involution {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (x : (R ⊗[k] A)ˣ) :
    changeUnit (A := A) f ((σ.baseChange R).units x) =
      (σ.baseChange S).units (changeUnit f x) :=
  Units.ext (σ.changeCoefficients_involution f x.val)

private theorem changeUnit_scalar {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (a : Rˣ) :
    changeUnit (A := A) f (scalarUnits a) =
      scalarUnits (Units.map f.toMonoidHom a) :=
  Units.ext (changeCoefficients_scalar f a.val)

private def changePair {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) : ((R ⊗[k] A)ˣ × Rˣ) →* ((S ⊗[k] A)ˣ × Sˣ) :=
  (changeUnit f).prodMap (Units.map f.toMonoidHom)

private theorem changePair_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] (f : R →ₐ[k] S) (g : S →ₐ[k] T)
    (a : (R ⊗[k] A)ˣ × Rˣ) :
    changePair g (changePair f a) = changePair (g.comp f) a := by
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients g (changeCoefficients f a.1.val) =
      changeCoefficients (g.comp f) a.1.val
    rw [← AlgHom.comp_apply, changeCoefficients_comp]
  · exact Units.ext rfl

private def pointInProduct (R : Type u) [CommRing R] [Algebra k R] :
    (G).affinePoints (Test(R)) →* ((R ⊗[k] A)ˣ × Rˣ) :=
  (σ.baseChange R).similitudes.subtype.comp (affinePointsEquiv b σ (Test(R))).toMonoidHom

private theorem pointInProduct_naturality {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (x : (G).affinePoints (Test(R))) :
    pointInProduct b σ S ((G).affinePointMap (CommAlgCat.ofHom f) x) =
      changePair f (pointInProduct b σ R x) :=
  congrArg Subtype.val (affinePointsEquiv_naturality b σ (CommAlgCat.ofHom f) x)

private def coefficientAut (L : Type u) [Field L] [Algebra k L] :
    (L ≃ₐ[k] L) →* RingAut (L ⊗[k] A) where
  toFun s := (Algebra.TensorProduct.congr s (AlgEquiv.refl : A ≃ₐ[k] A)).toRingEquiv
  map_one' := by
    change (Algebra.TensorProduct.congr AlgEquiv.refl AlgEquiv.refl).toRingEquiv = _
    rw [Algebra.TensorProduct.congr_refl]
    rfl
  map_mul' s t := by
    change (Algebra.TensorProduct.congr (t.trans s) (AlgEquiv.refl : A ≃ₐ[k] A)).toRingEquiv = _
    rw [show (AlgEquiv.refl : A ≃ₐ[k] A) = AlgEquiv.refl.trans AlgEquiv.refl from rfl,
      Algebra.TensorProduct.congr_trans]
    rfl

private def scalarAut (L : Type u) [Field L] [Algebra k L] : (L ≃ₐ[k] L) →* RingAut L where
  toFun s := s.toRingEquiv
  map_one' := RingEquiv.ext fun _ => rfl
  map_mul' _ _ := RingEquiv.ext fun _ => rfl

variable {L : Type u} [Field L] [Algebra k L]

local notation "σL" => σ.baseChange L
local notation "cocyclePair(" ξ "," s ")" => pointInProduct b σ L (GaloisCocycle.value ξ s)

/-- A similitude cocycle with primitives for its unit and multiplier coordinates.
The multiplier primitive corrects the Gram unit so that it descends to the ground field. -/
structure SimilitudeGramDescent (ξ : Cocycle G (GaloisCocycle.cover k L)) where
  primitive : (L ⊗[k] A)ˣ
  multiplierPrimitive : Lˣ
  gram : Aˣ
  gram_symmetric : σ (gram : A) = (gram : A)
  unit_coboundary : ∀ s : L ≃ₐ[k] L, (cocyclePair(ξ,s)).1 =
    primitive * (changeUnit s.toAlgHom primitive)⁻¹
  multiplier_coboundary : ∀ s : L ≃ₐ[k] L, (cocyclePair(ξ,s)).2 =
    multiplierPrimitive * (Units.map s.toMonoidHom multiplierPrimitive)⁻¹
  tensor_gram : (1 : L) ⊗ₜ[k] (gram : A) =
    (primitive⁻¹ * (σL).units primitive⁻¹ * scalarUnits multiplierPrimitive : (L ⊗[k] A)ˣ)

variable [FiniteDimensional k L] [IsGalois k L]

set_option maxHeartbeats 650000 in
/-- The cocycle equations for the unit and multiplier coordinates descend the
Gram unit associated to the given primitives. -/
theorem exists_similitudeGramDescent_of_primitives (ξ : Cocycle G (GaloisCocycle.cover k L))
    (p : (L ⊗[k] A)ˣ) (a : Lˣ)
    (hp : ∀ s : L ≃ₐ[k] L, (cocyclePair(ξ,s)).1 = p * (changeUnit s.toAlgHom p)⁻¹)
    (ha : ∀ s : L ≃ₐ[k] L,
      (cocyclePair(ξ,s)).2 = a * (Units.map s.toMonoidHom a)⁻¹) :
    ∃ d : SimilitudeGramDescent b σ ξ, d.primitive = p ∧ d.multiplierPrimitive = a := by
  let : Module.Finite k A := Module.Finite.of_basis b
  let c (s : L ≃ₐ[k] L) := cocyclePair(ξ,s)
  change ∀ s, (c s).1 = _ at hp
  change ∀ s, (c s).2 = _ at ha
  let T := p⁻¹ * (σL).units p⁻¹ * scalarUnits a
  have hfixed (s : L ≃ₐ[k] L) : coefficientConjugate k L A s T.val = T.val := by
    have hpinv : changeUnit s.toAlgHom p⁻¹ = p⁻¹ * (c s).1 := by
      rw [_root_.map_inv, hp, ← mul_assoc, inv_mul_cancel, one_mul]
    have hscale : (c s).1 * (σL).units (c s).1 = scalarUnits (c s).2 :=
      ((σL).mem_similitudes_iff_units _).mp
        (affinePointsEquiv b σ (Test(L)) (GaloisCocycle.value ξ s)).prop
    have hscalar : (c s).2 * Units.map s.toMonoidHom a = a :=
      eq_mul_inv_iff_mul_eq.mp (ha s)
    change (changeUnit s.toAlgHom T).val = T.val
    apply congrArg Units.val
    calc
      _ = p⁻¹ * scalarUnits (c s).2 * (σL).units p⁻¹ * scalarUnits (Units.map s.toMonoidHom a) := by
        change changeUnit s.toAlgHom (p⁻¹ * (σL).units p⁻¹ * scalarUnits a) = _
        rw [_root_.map_mul, _root_.map_mul, changeUnit_scalar,
          changeUnit_involution, hpinv, units_mul]
        simp only [mul_assoc, ← hscale]
        rfl
      _ = T := by
        rw [mul_assoc p⁻¹ (scalarUnits (c s).2), (scalarUnits_commute _ _).eq]
        simp only [T, mul_assoc]
        rw [← (scalarUnits (R := L) (A := L ⊗[k] A)).map_mul, hscalar]
  obtain ⟨g, hg⟩ := UnitaryAlgebra.exists_unit_of_fixed T hfixed
  have hsym : σ (g : A) = g := by
    apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
    change (1 : L) ⊗ₜ[k] σ g = (1 : L) ⊗ₜ[k] (g : A)
    rw [← baseChange_tmul, hg]
    change ((σL).units T).val = T.val
    apply congrArg Units.val
    rw [show (σL).units T = scalarUnits a * (p⁻¹ * (σL).units p⁻¹) by
      simp only [T, units_mul, units_units, units_scalarUnits]]
    exact (scalarUnits_commute _ _).eq
  exact ⟨⟨p, a, g, hsym, hp, ha, hg⟩, rfl, rfl⟩

set_option maxHeartbeats 650000 in
/-- Hilbert 90 for the ambient algebra units and for the multiplier gives a
Galois-invariant symmetric Gram unit. -/
theorem exists_similitudeGramDescent [Infinite k] (ξ : Cocycle G (GaloisCocycle.cover k L)) :
    Nonempty (SimilitudeGramDescent b σ ξ) := by
  let : Module.Finite k A := Module.Finite.of_basis b
  let H : Subgroup (L ≃ₐ[k] L) := ⊤
  let c (s : L ≃ₐ[k] L) := cocyclePair(ξ,s)
  have h₁ : c 1 = 1 := by
    change pointInProduct b σ L (GaloisCocycle.value ξ 1) = 1
    rw [GaloisCocycle.value_one, _root_.map_one]
  have hmul (s t : L ≃ₐ[k] L) :
      c (s * t) = c s * changePair s.toAlgHom (c t) := by
    change pointInProduct b σ L (GaloisCocycle.value ξ (s * t)) = _
    rw [GaloisCocycle.value_mul, _root_.map_mul]
    exact congrArg (c s * ·) (pointInProduct_naturality b σ s.toAlgHom (GaloisCocycle.value ξ t))
  obtain ⟨p, hp₀⟩ := Langlands.Algebra.exists_unit_coboundary H
    ((coefficientAut (A := A) L).comp H.subtype)
    (fun s => coefficientConjugate_smul k L A s.val)
    (fun s => (c s.val).1) (congrArg Prod.fst h₁) (fun s t => congrArg Prod.fst (hmul s.val t.val))
  obtain ⟨a, ha₀⟩ := Langlands.Algebra.exists_unit_coboundary H
    ((scalarAut L).comp H.subtype) (fun s x y => s.val.map_mul x y)
    (fun s => (c s.val).2) (congrArg Prod.snd h₁) (fun s t => congrArg Prod.snd (hmul s.val t.val))
  have hp (s : L ≃ₐ[k] L) : (c s).1 = p * (changeUnit s.toAlgHom p)⁻¹ :=
    eq_mul_inv_of_mul_eq (hp₀ ⟨s, Subgroup.mem_top s⟩)
  have ha (s : L ≃ₐ[k] L) : (c s).2 = a * (Units.map s.toMonoidHom a)⁻¹ :=
    eq_mul_inv_of_mul_eq (ha₀ ⟨s, Subgroup.mem_top s⟩)
  obtain ⟨d, _, _⟩ := exists_similitudeGramDescent_of_primitives b σ ξ p a hp ha
  exact ⟨d⟩

set_option maxHeartbeats 650000 in
/-- A factorization of the descended Gram unit over the base field gives a
similitude primitive on the original finite Galois cover. -/
theorem SimilitudeGramDescent.isTrivial_of_gram_factor
    {ξ : Cocycle G (GaloisCocycle.cover k L)} (d : SimilitudeGramDescent b σ ξ)
    (x : Aˣ) (c : kˣ) (hx : d.gram = x * σ.units x * scalarUnits c) :
    ξ.IsTrivial := by
  let j := Units.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toMonoidHom
  let i := Units.map (algebraMap k L).toMonoidHom
  have hj (z : Aˣ) : j (σ.units z) = (σL).units (j z) :=
    Units.ext (σ.baseChange_tmul L 1 z.val).symm
  have hc : j (scalarUnits c) = scalarUnits (i c) := by
    apply Units.ext
    change (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A)
        (algebraMap k A (c : k)) = algebraMap L (L ⊗[k] A) (algebraMap k L c)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k L]
  have hg : j d.gram = (d.primitive)⁻¹ * (σL).units (d.primitive)⁻¹ *
      scalarUnits d.multiplierPrimitive := Units.ext d.tensor_gram
  let y := d.primitive * j x
  let a := d.multiplierPrimitive * (i c)⁻¹
  have hy : y * (σL).units y = scalarUnits a := by
    have h := congrArg j hx
    rw [_root_.map_mul, _root_.map_mul, hj, hc] at h
    have h' := (eq_mul_inv_iff_mul_eq.mpr h.symm :
      j x * (σL).units (j x) = j d.gram * (scalarUnits (i c))⁻¹)
    calc
      _ = d.primitive * (j x * (σL).units (j x)) * (σL).units d.primitive := by
        simp only [y, units_mul, mul_assoc]
      _ = scalarUnits a := by
        rw [h', hg, ← _root_.map_inv, mul_assoc (d.primitive⁻¹ * (σL).units d.primitive⁻¹),
          ← (scalarUnits (A := L ⊗[k] A)).map_mul]
        simp only [mul_assoc, units_inv]
        rw [(scalarUnits_commute a ((σL).units d.primitive)).eq]
        group
  let z : (σL).similitudes := ⟨(y, a), ((σL).mem_similitudes_iff_units _).mpr hy⟩
  let f := (affinePointsEquiv b σ (Test(L))).symm z
  have hf : pointInProduct b σ L f = (y, a) :=
    congrArg Subtype.val ((affinePointsEquiv b σ (Test(L))).apply_symm_apply z)
  refine (GaloisCocycle.isTrivial_iff ξ).mpr ⟨f, fun s => ?_⟩
  apply ((Subtype.val_injective.comp (affinePointsEquiv b σ (Test(L))).injective) :
    Function.Injective (pointInProduct b σ L))
  have hs : pointInProduct b σ L (GaloisPoint.conjugate k L G s f) =
      changePair s.toAlgHom (pointInProduct b σ L f) := pointInProduct_naturality b σ s.toAlgHom f
  have hjx : changeUnit s.toAlgHom (j x) = j x := by
    apply Units.ext
    change changeCoefficients s.toAlgHom ((1 : L) ⊗ₜ[k] (x : A)) = _
    rw [changeCoefficients_tmul, _root_.map_one]
    rfl
  have hci : Units.map s.toMonoidHom (i c) = i c := Units.ext (s.commutes (c : k))
  change (pointInProduct b σ L) (GaloisCocycle.value ξ s) =
    (pointInProduct b σ L) (f * (GaloisPoint.conjugate k L G s f)⁻¹)
  rw [_root_.map_mul, _root_.map_inv, hs, hf]
  apply Prod.ext
  · change (cocyclePair(ξ,s)).1 = y * (changeUnit s.toAlgHom y)⁻¹
    rw [d.unit_coboundary, show changeUnit s.toAlgHom y =
      changeUnit s.toAlgHom d.primitive * j x by
        dsimp only [y]
        rw [_root_.map_mul, hjx]]
    dsimp only [y]
    group
  · change (cocyclePair(ξ,s)).2 = a * (Units.map s.toMonoidHom a)⁻¹
    rw [d.multiplier_coboundary, show Units.map s.toMonoidHom a =
      Units.map s.toMonoidHom d.multiplierPrimitive * (i c)⁻¹ by
      dsimp only [a]
      rw [_root_.map_mul, _root_.map_inv, hci]]
    dsimp only [a]
    group

section Local

variable {K M : Type u} [Field K] [Field M] [Algebra k K] [Algebra k M] [Algebra K M]
  [IsScalarTower k K M] [FiniteDimensional K M] [IsGalois K M]

include b in
private theorem exists_changeUnit_eq_of_fixed (x : (M ⊗[k] A)ˣ)
    (hx : ∀ s : M ≃ₐ[K] M, changeUnit (s.restrictScalars k).toAlgHom x = x) :
    ∃ a : (K ⊗[k] A)ˣ, changeUnit (IsScalarTower.toAlgHom k K M) a = x := by
  let e := b.reindex (Fintype.equivFin I)
  let U := FiniteAlgebraUnits.groupScheme e
  let eR (R : Type u) [CommRing R] [Algebra k R] :=
    FiniteAlgebraUnits.affinePointsEquiv e (Test(R))
  let z : relativeFixedSubgroup k K M U := ⟨(eR M).symm x, fun s => by
    apply (eR M).injective
    have h := FiniteAlgebraUnits.affinePointsEquiv_naturality e
      (CommAlgCat.ofHom (s.restrictScalars k).toAlgHom) ((eR M).symm x)
    change eR M (relativeConjugate k K M U s ((eR M).symm x)) =
      changeUnit (s.restrictScalars k).toAlgHom (eR M ((eR M).symm x)) at h
    rw [h, MulEquiv.apply_symm_apply, hx]⟩
  let r := (relativeFixedEquiv k K M U).symm z
  have hr : relativeExtend k K M U r = z.val := relativeExtend_descend k K M U z
  refine ⟨eR K r, ?_⟩
  have h := (FiniteAlgebraUnits.affinePointsEquiv_naturality e
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k K M)) r).symm
  change changeUnit (IsScalarTower.toAlgHom k K M) (eR K r) =
    eR M (relativeExtend k K M U r) at h
  exact h.trans ((congrArg (eR M) hr).trans ((eR M).apply_symm_apply x))

include b in
private theorem exists_changePair_eq_of_fixed (x : (M ⊗[k] A)ˣ × Mˣ)
    (hx : ∀ s : M ≃ₐ[K] M, changePair (s.restrictScalars k).toAlgHom x = x) :
    ∃ a : (K ⊗[k] A)ˣ × Kˣ, changePair (IsScalarTower.toAlgHom k K M) a = x := by
  obtain ⟨a, ha⟩ := exists_changeUnit_eq_of_fixed b x.1 fun s => congrArg Prod.fst (hx s)
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (x.2 : M)).mpr fun s =>
    congrArg (fun z : (M ⊗[k] A)ˣ × Mˣ => (z.2 : M)) (hx s)
  have hc₀ : c ≠ 0 := fun h => x.2.ne_zero (hc.symm.trans (h ▸ _root_.map_zero _))
  exact ⟨(a, Units.mk0 c hc₀), Prod.ext ha (Units.ext hc)⟩

omit [FiniteDimensional k L] in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 850000 in
private theorem SimilitudeGramDescent.gramAt_of_trivialPullback_over
    {ξ : Cocycle (groupScheme b σ) (GaloisCocycle.cover k L)}
    (d : SimilitudeGramDescent b σ (L := L) ξ) [Algebra L M] [IsScalarTower k L M]
    (hξ : (ξ.baseChangePullback (Spec.algebraMap k K)).IsTrivial) :
    ∃ (x : (K ⊗[k] A)ˣ) (a : Kˣ), (1 : K) ⊗ₜ[k] (d.gram : A) =
      (x * (σ.baseChange K).units x * scalarUnits a : (K ⊗[k] A)ˣ) := by
  obtain ⟨y, hy⟩ := GaloisCocycle.exists_galois_coboundary_of_baseChange_isTrivial
    (K := K) (M := M) ξ hξ
  let f := IsScalarTower.toAlgHom k K M
  let g := IsScalarTower.toAlgHom k L M
  let B := changePair g (d.primitive, d.multiplierPrimitive)
  let Y := pointInProduct b σ M y
  let r := Y⁻¹ * B
  have hfixed (s : M ≃ₐ[K] M) : changePair (s.restrictScalars k).toAlgHom r = r := by
    let s₀ := s.restrictScalars k
    let s₁ := s₀.restrictNormal L
    let h := changePair s₀.toAlgHom (A := A)
    have hcomp : s₀.toAlgHom.comp g = g.comp s₁.toAlgHom :=
      AlgHom.ext fun x => (s₀.restrictNormal_commutes L x).symm
    have hB : changePair g (changePair s₁.toAlgHom (d.primitive, d.multiplierPrimitive)) = h B := by
      rw [changePair_comp, ← hcomp, ← changePair_comp]
    have hlocal : changePair g (cocyclePair(ξ,s₁)) = Y * (h Y)⁻¹ := by
      have he := congrArg (pointInProduct b σ M) (hy s)
      change pointInProduct b σ M ((G).affinePointMap (CommAlgCat.ofHom g) (GaloisCocycle.value ξ s₁)) =
        pointInProduct b σ M (y * ((G).affinePointMap (CommAlgCat.ofHom s₀.toAlgHom) y)⁻¹) at he
      rwa [pointInProduct_naturality, _root_.map_mul, _root_.map_inv, pointInProduct_naturality] at he
    have hglobal : changePair g (cocyclePair(ξ,s₁)) = B * (h B)⁻¹ := by
      have hpair : cocyclePair(ξ,s₁) =
          (d.primitive, d.multiplierPrimitive) *
            (changePair s₁.toAlgHom (d.primitive, d.multiplierPrimitive))⁻¹ :=
        Prod.ext (d.unit_coboundary s₁) (d.multiplier_coboundary s₁)
      rw [hpair, _root_.map_mul, _root_.map_inv, hB]
    have he := congrArg (fun a => Y⁻¹ * a * h B) (hglobal.symm.trans hlocal)
    change Y⁻¹ * (B * (h B)⁻¹) * h B = Y⁻¹ * (Y * (h Y)⁻¹) * h B at he
    change h (Y⁻¹ * B) = Y⁻¹ * B
    rw [_root_.map_mul, _root_.map_inv]
    group at he
    simpa only [zpow_neg_one] using he.symm
  obtain ⟨a, ha⟩ := exists_changePair_eq_of_fixed b r hfixed
  have hA : changeUnit f a.1 = r.1 := congrArg Prod.fst ha
  have hS : Units.map f.toMonoidHom a.2 = r.2 := congrArg Prod.snd ha
  let σM := σ.baseChange M
  have hYm : Y.1⁻¹ * σM.units Y.1⁻¹ = scalarUnits Y.2⁻¹ :=
    (σM.mem_similitudes_iff_units _).mp ((affinePointsEquiv b σ (Test(M)) y)⁻¹).prop
  have hgram : (1 : M) ⊗ₜ[k] (d.gram : A) =
      (B.1⁻¹ * σM.units B.1⁻¹ * scalarUnits B.2 : (M ⊗[k] A)ˣ) := by
    have he := congrArg (changeCoefficients (A := A) g) d.tensor_gram
    change _ = (changeUnit g
      (d.primitive⁻¹ * (σL).units d.primitive⁻¹ * scalarUnits d.multiplierPrimitive)).val at he
    rw [_root_.map_mul, _root_.map_mul, changeUnit_involution, changeUnit_scalar, _root_.map_inv] at he
    change (1 : M) ⊗ₜ[k] (d.gram : A) =
      ((changeUnit g d.primitive)⁻¹ * (σ.baseChange M).units (changeUnit g d.primitive)⁻¹ *
        scalarUnits (Units.map g.toMonoidHom d.multiplierPrimitive) : (M ⊗[k] A)ˣ)
    simpa only [changeCoefficients_tmul, _root_.map_one] using he
  have hB₁ : B.1 = Y.1 * r.1 := congrArg Prod.fst (mul_inv_cancel_left Y B).symm
  have hB₂ : B.2 = Y.2 * r.2 := congrArg Prod.snd (mul_inv_cancel_left Y B).symm
  have hcalc : B.1⁻¹ * σM.units B.1⁻¹ * scalarUnits B.2 =
      r.1⁻¹ * σM.units r.1⁻¹ * scalarUnits r.2 := by
    calc
      _ = r.1⁻¹ * ((Y.1⁻¹ * σM.units Y.1⁻¹) * σM.units r.1⁻¹) *
          (scalarUnits Y.2 * scalarUnits r.2) := by
        rw [hB₁, hB₂, mul_inv_rev, units_mul, _root_.map_mul]
        simp only [mul_assoc]
      _ = _ := by
        rw [hYm, (scalarUnits_commute _ (σM.units r.1⁻¹)).eq]
        simp only [mul_assoc, _root_.map_inv]
        rw [← mul_assoc ((scalarUnits (R := M) (A := M ⊗[k] A)) Y.2)⁻¹, inv_mul_cancel, one_mul]
  refine ⟨a.1⁻¹, a.2, ?_⟩
  have hf : Function.Injective (changeCoefficients (A := A) f) :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap (LinearMap.id : A →ₗ[k] A)
      f.injective Function.injective_id
  apply hf
  have hel : changeCoefficients (A := A) f ((1 : K) ⊗ₜ[k] (d.gram : A)) =
      (1 : M) ⊗ₜ[k] (d.gram : A) := by simp
  rw [hel, hgram]
  change _ = (changeUnit f (a.1⁻¹ * (σ.baseChange K).units a.1⁻¹ * scalarUnits a.2)).val
  rw [_root_.map_mul, _root_.map_mul, changeUnit_involution, changeUnit_scalar, _root_.map_inv, hA, hS]
  exact congrArg Units.val hcalc

omit [Algebra k M] [Algebra K M] [IsScalarTower k K M] [FiniteDimensional K M] [IsGalois K M] in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 850000 in
/-- Triviality on the full base-changed cover gives a similitude of the
descended Gram form over the target field. -/
theorem SimilitudeGramDescent.gramAt_of_trivialPullback [CharZero K]
    {ξ : Cocycle (groupScheme b σ) (GaloisCocycle.cover k L)}
    (d : SimilitudeGramDescent b σ (L := L) ξ)
    (hξ : (ξ.baseChangePullback (Spec.algebraMap k K)).IsTrivial) :
    ∃ (x : (K ⊗[k] A)ˣ) (a : Kˣ), (1 : K) ⊗ₜ[k] (d.gram : A) =
      (x * (σ.baseChange K).units x * scalarUnits a : (K ⊗[k] A)ˣ) := by
  obtain ⟨M, _, _, _, _, _, _, _, _⟩ := CentralSimpleUnits.exists_finiteGalois_over_baseChange k K L
  exact d.gramAt_of_trivialPullback_over b σ (M := M) hξ

end Local

end Langlands.Shimura.AlgebraInvolution.SchemeModel
