import Langlands.Shimura.Unitary.HarrisUnitaryWeilRestriction
import Langlands.GroupScheme.Rational.NumberFieldWeilCocycleTransfer
import Langlands.GroupScheme.Rational.NumberFieldUnitaryAlgebraHasse
import Langlands.Algebra.CentralSimple.NumberFieldLandherr

/-! # The Hasse principle for the unitary group of the Harris datum -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

private def extendUnits {S T : Type u} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (f : S →ₐ[k] T) : (S ⊗[k] A)ˣ →* (T ⊗[k] A)ˣ :=
  Units.map (changeCoefficients f).toMonoidHom

private theorem extendUnits_involution (σ : AlgebraInvolution k A)
    {S T : Type u} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (f : S →ₐ[k] T) (x : (S ⊗[k] A)ˣ) :
    extendUnits f ((σ.baseChange S).units x) = (σ.baseChange T).units (extendUnits f x) :=
  Units.ext (σ.changeCoefficients_involution f x.val)

private theorem extendUnits_comp_apply {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] (f : R →ₐ[k] S) (g : S →ₐ[k] T)
    (x : (R ⊗[k] A)ˣ) : extendUnits g (extendUnits f x) = extendUnits (g.comp f) x := by
  apply Units.ext
  change changeCoefficients g (changeCoefficients f x.val) = changeCoefficients (g.comp f) x.val
  rw [← AlgHom.comp_apply, changeCoefficients_comp]

private theorem extendUnits_injective {R S : Type u} [Field R] [Field S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) : Function.Injective (extendUnits (A := A) f) := by
  have hinj : Function.Injective (changeCoefficients (A := A) f) :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap (LinearMap.id : A →ₗ[k] A)
      f.injective Function.injective_id
  intro x y h
  exact Units.ext (hinj (congrArg Units.val h))

private def includeUnit (K : Type u) [CommRing K] [Algebra k K] : Aˣ →* (K ⊗[k] A)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toMonoidHom

private theorem extendUnits_includeUnit {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (a : Aˣ) :
    extendUnits f (includeUnit R a) = includeUnit S a :=
  Units.ext (by simp [extendUnits, includeUnit, Algebra.TensorProduct.includeRight_apply])

private theorem baseChange_units_includeUnit (σ : AlgebraInvolution k A) (L : Type u)
    [CommRing L] [Algebra k L] (a : Aˣ) :
    (σ.baseChange L).units (includeUnit L a) = includeUnit L (σ.units a) := rfl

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

variable {κ : Type u} [Fintype κ] (b : Module.Basis κ k A) (σ : AlgebraInvolution k A)

local notation "U" => unitaryGroupScheme b σ
local notation "Points[" S "]" => GroupScheme.affinePoints U (CommAlgCat.of k S)

private def pointUnit (L : Type u) [CommRing L] [Algebra k L] : Points[L] →* (L ⊗[k] A)ˣ :=
  (σ.baseChange L).unitary.subtype.comp (unitaryAffinePointsEquiv b σ (CommAlgCat.of k L)).toMonoidHom

private theorem pointUnit_injective (L : Type u) [CommRing L] [Algebra k L] :
    Function.Injective (pointUnit b σ L) :=
  Subtype.val_injective.comp (unitaryAffinePointsEquiv b σ (CommAlgCat.of k L)).injective

private theorem pointUnit_unitary (L : Type u) [CommRing L] [Algebra k L] (x : Points[L]) :
    pointUnit b σ L x * (σ.baseChange L).units (pointUnit b σ L x) = 1 :=
  Units.ext (((σ.baseChange L).mem_unitary_iff _).mp
    (unitaryAffinePointsEquiv b σ (CommAlgCat.of k L) x).property)

private theorem pointUnit_naturality {S T : Type u} [CommRing S] [CommRing T]
    [Algebra k S] [Algebra k T] (f : S →ₐ[k] T) (x : Points[S]) :
    pointUnit b σ T ((U).affinePointMap (CommAlgCat.ofHom f) x) =
      extendUnits f (pointUnit b σ S x) :=
  congrArg Subtype.val (unitaryAffinePointsEquiv_naturality b σ (CommAlgCat.ofHom f) x)

variable {L : Type u} [Field L] [Algebra k L]

/-- The descended symmetric unit of a unitary cocycle, with its unit primitive on the
original coefficient cover. -/
structure UnitaryGramDescent (ξ : Cocycle U (GaloisCocycle.cover k L)) where
  primitive : (L ⊗[k] A)ˣ
  gram : Aˣ
  gram_symmetric : σ (gram : A) = gram
  coboundary : ∀ s : L ≃ₐ[k] L,
    pointUnit b σ L (GaloisCocycle.value ξ s) =
      primitive * (extendUnits s.toAlgHom primitive)⁻¹
  tensor_gram : includeUnit L gram = primitive⁻¹ * (σ.baseChange L).units primitive⁻¹

variable [FiniteDimensional k L] [IsGalois k L]

/-- A unitary cocycle has a symmetric Gram form descended along the finite Galois cover. -/
theorem exists_unitaryGramDescent [Infinite k] (ξ : Cocycle U (GaloisCocycle.cover k L)) :
    Nonempty (UnitaryGramDescent b σ ξ) := by
  let : Module.Finite k A := Module.Finite.of_basis b
  let H : Subgroup (L ≃ₐ[k] L) := ⊤
  let c (s : L ≃ₐ[k] L) := pointUnit b σ L (GaloisCocycle.value ξ s)
  have hc₁ : c 1 = 1 := by
    change pointUnit b σ L (GaloisCocycle.value ξ 1) = 1
    rw [GaloisCocycle.value_one]
    exact (pointUnit b σ L).map_one
  have hc (s t : L ≃ₐ[k] L) : c (s * t) = c s * extendUnits s.toAlgHom (c t) := by
    change pointUnit b σ L (GaloisCocycle.value ξ (s * t)) = _
    rw [GaloisCocycle.value_mul, _root_.map_mul]
    exact congrArg (c s * ·) (pointUnit_naturality b σ s.toAlgHom (GaloisCocycle.value ξ t))
  obtain ⟨p, hp₀⟩ := Langlands.Algebra.exists_unit_coboundary H
    ((coefficientAut (A := A) L).comp H.subtype)
    (fun s => Langlands.GaloisAlgebraDescent.coefficientConjugate_smul k L A s.val)
    (fun s => c s.val) hc₁ (fun s t => hc s.val t.val)
  have hp (s : L ≃ₐ[k] L) : c s = p * (extendUnits s.toAlgHom p)⁻¹ :=
    eq_mul_inv_of_mul_eq (hp₀ ⟨s, Subgroup.mem_top s⟩)
  let t := p⁻¹ * (σ.baseChange L).units p⁻¹
  have ht (s : L ≃ₐ[k] L) : Langlands.GaloisAlgebraDescent.coefficientConjugate k L A s t.val = t := by
    have h : extendUnits s.toAlgHom p⁻¹ = p⁻¹ * c s := by
      rw [_root_.map_inv, hp, ← mul_assoc, inv_mul_cancel, one_mul]
    have hc' : c s * (σ.baseChange L).units (c s) = 1 :=
      pointUnit_unitary b σ L (GaloisCocycle.value ξ s)
    change (extendUnits s.toAlgHom t).val = t.val
    apply congrArg Units.val
    calc
      _ = (p⁻¹ * c s) * ((σ.baseChange L).units (c s) * (σ.baseChange L).units p⁻¹) := by
        change extendUnits s.toAlgHom (p⁻¹ * (σ.baseChange L).units p⁻¹) = _
        rw [_root_.map_mul, extendUnits_involution, h, units_mul]
      _ = p⁻¹ * (c s * (σ.baseChange L).units (c s)) * (σ.baseChange L).units p⁻¹ := by
        simp only [mul_assoc]
      _ = t := by rw [hc', mul_one]
  obtain ⟨a, ha⟩ := UnitaryAlgebra.exists_unit_of_fixed t ht
  have ha' : includeUnit L a = t := Units.ext ha
  have hs : σ (a : A) = a := by
    apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
    change (1 : L) ⊗ₜ[k] σ a = (1 : L) ⊗ₜ[k] (a : A)
    rw [← baseChange_tmul, ha]
    change ((σ.baseChange L).units t).val = t.val
    simp only [t, units_mul, units_units]
  exact ⟨⟨p, a, hs, hp, ha'⟩⟩

section Local

variable {K : Type u} [Field K] [Algebra k K]

private def indexedBasis : Module.Basis (Fin (Fintype.card κ)) k A :=
  b.reindex (Fintype.equivFin κ)

local notation "Ambient" => FiniteAlgebraUnits.groupScheme (indexedBasis b)
local notation "unitsAt[" S "]" =>
  FiniteAlgebraUnits.affinePointsEquiv (indexedBasis b) (CommAlgCat.of k S)

omit [FiniteDimensional k L] in
private theorem UnitaryGramDescent.gramAt_of_trivialPullback_over
    {ξ : Cocycle (unitaryGroupScheme b σ) (GaloisCocycle.cover k L)}
    (d : UnitaryGramDescent b σ ξ)
    (M : Type u) [Field M] [Algebra k M] [Algebra K M] [Algebra L M]
    [IsScalarTower k K M] [IsScalarTower k L M] [FiniteDimensional K M] [IsGalois K M]
    (hξ : (ξ.baseChangePullback (Spec.algebraMap k K)).IsTrivial) :
    ∃ x : (K ⊗[k] A)ˣ, includeUnit K d.gram = x * (σ.baseChange K).units x := by
  obtain ⟨y, hy⟩ := GaloisCocycle.exists_galois_coboundary_of_baseChange_isTrivial
    (K := K) (M := M) ξ hξ
  let f := IsScalarTower.toAlgHom k K M
  let g := IsScalarTower.toAlgHom k L M
  let B := extendUnits g d.primitive
  let Y := pointUnit b σ M y
  have hY : Y * (σ.baseChange M).units Y = 1 := pointUnit_unitary b σ M y
  have hfix (s : M ≃ₐ[K] M) : extendUnits (s.restrictScalars k).toAlgHom (Y⁻¹ * B) = Y⁻¹ * B := by
    let s₀ := s.restrictScalars k
    let s₁ := s₀.restrictNormal L
    let c := pointUnit b σ L (GaloisCocycle.value ξ s₁)
    have hcomp : s₀.toAlgHom.comp g = g.comp s₁.toAlgHom :=
      AlgHom.ext fun x => (s₀.restrictNormal_commutes L x).symm
    have hB : extendUnits g (extendUnits s₁.toAlgHom d.primitive) =
        extendUnits s₀.toAlgHom B := by
      rw [extendUnits_comp_apply, ← hcomp, ← extendUnits_comp_apply]
    have h := congrArg (pointUnit b σ M) (hy s)
    change pointUnit b σ M ((U).affinePointMap (CommAlgCat.ofHom g) (GaloisCocycle.value ξ s₁)) =
      pointUnit b σ M (y * ((U).affinePointMap (CommAlgCat.ofHom s₀.toAlgHom) y)⁻¹) at h
    rw [pointUnit_naturality, _root_.map_mul, _root_.map_inv, pointUnit_naturality] at h
    change extendUnits g c = Y * (extendUnits s₀.toAlgHom Y)⁻¹ at h
    have hc : extendUnits g c = B * (extendUnits s₀.toAlgHom B)⁻¹ := by
      change extendUnits g (pointUnit b σ L (GaloisCocycle.value ξ s₁)) = _
      rw [d.coboundary, _root_.map_mul, _root_.map_inv, hB]
    have hq := congrArg (fun z => Y⁻¹ * z * extendUnits s₀.toAlgHom B) (hc.symm.trans h)
    change Y⁻¹ * (B * (extendUnits s₀.toAlgHom B)⁻¹) * extendUnits s₀.toAlgHom B =
      Y⁻¹ * (Y * (extendUnits s₀.toAlgHom Y)⁻¹) * extendUnits s₀.toAlgHom B at hq
    rw [_root_.map_mul, _root_.map_inv]
    group at hq
    simpa only [zpow_neg_one] using hq.symm
  let z : relativeFixedSubgroup k K M Ambient :=
    ⟨unitsAt[M].symm (Y⁻¹ * B), fun s => by
      apply unitsAt[M].injective
      have h := FiniteAlgebraUnits.affinePointsEquiv_naturality (indexedBasis b)
        (CommAlgCat.ofHom (s.restrictScalars k).toAlgHom) (unitsAt[M].symm (Y⁻¹ * B))
      change unitsAt[M] (relativeConjugate k K M Ambient s (unitsAt[M].symm (Y⁻¹ * B))) =
        extendUnits (s.restrictScalars k).toAlgHom (unitsAt[M] (unitsAt[M].symm (Y⁻¹ * B))) at h
      rw [h, MulEquiv.apply_symm_apply, hfix]⟩
  let r := (relativeFixedEquiv k K M Ambient).symm z
  have hr : extendUnits f (unitsAt[K] r) = Y⁻¹ * B := by
    have h := (FiniteAlgebraUnits.affinePointsEquiv_naturality (indexedBasis b)
      (CommAlgCat.ofHom f) r).symm
    change extendUnits f (unitsAt[K] r) = unitsAt[M] (relativeExtend k K M Ambient r) at h
    rw [show relativeExtend k K M Ambient r = z.val from relativeExtend_descend k K M Ambient z] at h
    exact h.trans (unitsAt[M].apply_symm_apply _)
  let p := (unitsAt[K] r)⁻¹
  have hp : extendUnits f p = B⁻¹ * Y := by
    change extendUnits f ((unitsAt[K] r)⁻¹) = B⁻¹ * Y
    rw [_root_.map_inv, hr, mul_inv_rev, inv_inv]
  have hgram := congrArg (extendUnits g) d.tensor_gram
  rw [extendUnits_includeUnit, _root_.map_mul, extendUnits_involution, _root_.map_inv] at hgram
  refine ⟨p, extendUnits_injective f ?_⟩
  rw [extendUnits_includeUnit, _root_.map_mul, extendUnits_involution, hp, units_mul]
  change includeUnit M d.gram = B⁻¹ * (σ.baseChange M).units B⁻¹ at hgram
  symm
  calc
    _ = B⁻¹ * (Y * (σ.baseChange M).units Y) * (σ.baseChange M).units B⁻¹ := by
      simp only [mul_assoc]
    _ = B⁻¹ * (σ.baseChange M).units B⁻¹ := by rw [hY, mul_one]
    _ = _ := hgram.symm

/-- Local triviality on the full base-changed cover gives a local Gram congruence. -/
theorem UnitaryGramDescent.gramAt_of_trivialPullback [CharZero K]
    {ξ : Cocycle (unitaryGroupScheme b σ) (GaloisCocycle.cover k L)}
    (d : UnitaryGramDescent b σ ξ)
    (hξ : (ξ.baseChangePullback (Spec.algebraMap k K)).IsTrivial) :
    ∃ x : (K ⊗[k] A)ˣ, includeUnit K d.gram = x * (σ.baseChange K).units x := by
  obtain ⟨M, _, _, _, _, _, _, _, _⟩ := CentralSimpleUnits.exists_finiteGalois_over_baseChange k K L
  exact UnitaryGramDescent.gramAt_of_trivialPullback_over b σ d M hξ

end Local

/-- A solution of the descended Gram equation gives a primitive in the unitary group. -/
theorem UnitaryGramDescent.isTrivial_of_gram
    {ξ : Cocycle U (GaloisCocycle.cover k L)} (d : UnitaryGramDescent b σ ξ)
    (x : Aˣ) (hx : d.gram = x * σ.units x) : ξ.IsTrivial := by
  let a := includeUnit (k := k) L x
  let p := d.primitive
  have hg : a * (σ.baseChange L).units a = p⁻¹ * (σ.baseChange L).units p⁻¹ := by
    change includeUnit L x * (σ.baseChange L).units (includeUnit L x) = _
    rw [baseChange_units_includeUnit, ← _root_.map_mul, ← hx]
    exact d.tensor_gram
  let w := p * a
  have hw : w * (σ.baseChange L).units w = 1 := by
    change (p * a) * (σ.baseChange L).units (p * a) = 1
    rw [units_mul]
    calc
      _ = p * (a * (σ.baseChange L).units a) * (σ.baseChange L).units p := by
        simp only [mul_assoc]
      _ = 1 := by rw [hg, ← mul_assoc p, mul_inv_cancel, one_mul, units_inv, inv_mul_cancel]
  let e := unitaryAffinePointsEquiv b σ (CommAlgCat.of k L)
  let t : (σ.baseChange L).unitary := ⟨w, ((σ.baseChange L).mem_unitary_iff w).mpr
    (congrArg Units.val hw)⟩
  let q := e.symm t
  have hq : pointUnit b σ L q = w := congrArg Subtype.val (e.apply_symm_apply t)
  refine (GaloisCocycle.isTrivial_iff ξ).mpr ⟨q, fun s => pointUnit_injective b σ L ?_⟩
  rw [_root_.map_mul, _root_.map_inv, hq]
  change pointUnit b σ L (GaloisCocycle.value ξ s) =
    w * (pointUnit b σ L ((U).affinePointMap (CommAlgCat.ofHom s.toAlgHom) q))⁻¹
  rw [pointUnit_naturality, hq, d.coboundary]
  change p * (extendUnits s.toAlgHom p)⁻¹ = (p * a) * (extendUnits s.toAlgHom (p * a))⁻¹
  rw [_root_.map_mul, show extendUnits s.toAlgHom a = a from extendUnits_includeUnit s.toAlgHom x]
  group

end Langlands.Shimura.AlgebraInvolution.SchemeModel

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField AlgebraInvolution.SchemeModel Quaternionic

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

private def landherrInvolution : FirstKindInvolution E A where
  toLinearMap := D.involution.linear
  map_one' := D.involution.map_one
  map_mul' := D.involution.map_mul
  involutive' := D.involution.involutive

/-- The unitary group over the totally real field has trivial Hasse kernel on finite
Galois covers, by Landherr's theorem. -/
theorem totallyRealUnitaryHasseKernel {L : Type} [Field L] [Algebra E L]
    [FiniteDimensional E L] [IsGalois E L]
    (ξ : Cocycle D.totallyRealUnitaryGroupScheme (GaloisCocycle.cover E L))
    (hξ : ξ.LocallyTrivial) : ξ.IsTrivial := by
  let : FiniteDimensional F A := D.finite
  let : Algebra.IsCentral F A := D.central
  let : IsSimpleRing A := D.simple
  let τ := landherrInvolution D
  have hτ (x : F) : τ (algebraMap F A x) = algebraMap F A (SU3Root.conjugation E F x) := by
    change D.involution (algebraMap F A x) = _
    rw [D.onCenter, SU3Root.conjugation_unique E F _ (cmConjugation_ne_one E F)]
  obtain ⟨d⟩ := exists_unitaryGramDescent D.totallyRealBasis D.involution ξ
  have hl (v : Langlands.Global.Place E) :
      ∃ x : (Langlands.Global.placeCompletion E v ⊗[E] A)ˣ,
        (1 : Langlands.Global.placeCompletion E v) ⊗ₜ[E] (d.gram : A) =
          (x : Langlands.Global.placeCompletion E v ⊗[E] A) *
            τ.baseChange (Langlands.Global.placeCompletion E v) x := by
    rcases v with v | v
    · let : CharZero v.Completion :=
        charZero_of_injective_algebraMap (algebraMap E v.Completion).injective
      obtain ⟨x, hx⟩ := UnitaryGramDescent.gramAt_of_trivialPullback
        D.totallyRealBasis D.involution d (K := v.Completion) (hξ (.inl v))
      exact ⟨x, congrArg Units.val hx⟩
    · let : CharZero (Langlands.Global.FiniteCompletion E v) :=
        charZero_of_injective_algebraMap (algebraMap E (Langlands.Global.FiniteCompletion E v)).injective
      obtain ⟨x, hx⟩ := UnitaryGramDescent.gramAt_of_trivialPullback
        D.totallyRealBasis D.involution d (K := Langlands.Global.FiniteCompletion E v) (hξ (.inr v))
      exact ⟨x, congrArg Units.val hx⟩
  obtain ⟨x, hx⟩ := Langlands.CentralSimple.numberFieldLandherr E F A τ hτ d.gram d.gram_symmetric hl
  exact UnitaryGramDescent.isTrivial_of_gram D.totallyRealBasis D.involution d x (Units.ext hx)

variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]

/-- The Hasse principle for the rational restriction of the unitary group on finite
field covers, by the Weil comparison and cocycle transfer. -/
theorem rationalUnitaryHasseKernel {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (ξ : Cocycle D.rationalUnitaryGroupScheme (ringTest ℚ L))
    (hξ : ξ.LocallyTrivial) : ξ.IsTrivial := by
  let e := D.rationalUnitaryWeilRestrictionIso
  let ζ := ξ.map e.inv
  obtain ⟨M, _, _, _, _, r, hloc, hdesc⟩ :=
    AffineWeil.exists_finiteGalois_transfer ℚ E D.totallyRealUnitaryGroupScheme ζ (hξ.map e.inv)
  have hM := D.totallyRealUnitaryHasseKernel
    ((AffineWeil.transferCocycle ℚ E D.totallyRealUnitaryGroupScheme ζ).refine r) hloc
  obtain ⟨f, hf⟩ := (hdesc hM).map e.hom
  refine ⟨f, fun a b => ?_⟩
  have h := hf a b
  change (ξ.toFun a b ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = _ at h
  rwa [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id] at h

end Langlands.Shimura.CentralSimpleUnitaryData
