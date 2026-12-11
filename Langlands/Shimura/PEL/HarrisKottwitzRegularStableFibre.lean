import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerTorus
import Langlands.Shimura.PEL.HarrisKottwitzRegularGramArithmetic
import Langlands.Shimura.Unitary.SimilitudeGramConjugacy
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! # Transport of rational conjugacy fibers in a regular stable class -/

noncomputable section

open NumberField Langlands.CentralSimple Langlands.Global
open Langlands.GroupScheme.SU3Root Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.KottwitzGlobal
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "s" => D.rationalInvolution
local notation "Gℚ" => (s).similitudes
local notation "Af" => FiniteAdeles ℚ
local notation "atReal" => (s).diagonalPoints ℝ
local notation "atFinite" => (s).finiteAdelicDiagonal
local notation "Gram" => (s).leftGram

private theorem commute_of_equivCentralizer {G C : Type} [Group G] [CommGroup C] {g x y : G}
    (e : C ≃* Subgroup.centralizer ({g} : Set G)) (hx : Commute x g) (hy : Commute y g) :
    Commute x y := by
  let x' : Subgroup.centralizer ({g} : Set G) := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr hx.eq⟩
  let y' : Subgroup.centralizer ({g} : Set G) := ⟨y, Subgroup.mem_centralizer_singleton_iff.mpr hy.eq⟩
  have h := congrArg (fun z : C => (e z : G)) (mul_comm (e.symm x') (e.symm y'))
  change x * y = y * x
  simpa only [_root_.map_mul, Subgroup.coe_mul, e.apply_symm_apply, x', y'] using h

omit [IsScalarTower ℚ K A] in
private theorem regularRationalUnits_commute (hD : D.IsDivision) {g₀ : Gℚ}
    (hreg : IsRegularRational D g₀) (b c : Aˣ)
    (hb : Commute b ((s).underlyingUnit g₀)) (hc : Commute c ((s).underlyingUnit g₀)) :
    Commute b c := by
  let B := (s).similitudeCentralizerAlgebra g₀
  let : CommRing B := { (inferInstance : Ring B) with
    mul_comm := regularCentralizer_mul_comm D hD hreg }
  exact commute_of_equivCentralizer (elementCentralizerUnits (F := ℚ) ((s).underlyingUnit g₀)) hb hc

omit [IsScalarTower ℚ K A] in
private theorem regularExtendedUnits_commute (hD : D.IsDivision) {g₀ : Gℚ}
    (hreg : IsRegularRational D g₀) (R : Type) [CommRing R] [Algebra ℚ R]
    (b c : (R ⊗[ℚ] A)ˣ)
    (hb : Commute b (extendUnit (F := ℚ) R ((s).underlyingUnit g₀)))
    (hc : Commute c (extendUnit (F := ℚ) R ((s).underlyingUnit g₀))) : Commute b c := by
  let B := (s).similitudeCentralizerAlgebra g₀
  let : CommRing B := { (inferInstance : Ring B) with
    mul_comm := regularCentralizer_mul_comm D hD hreg }
  exact commute_of_equivCentralizer (C := (R ⊗[ℚ] B)ˣ)
    (baseChangeElementCentralizerUnits (F := ℚ) R ((s).underlyingUnit g₀)) hb hc

private abbrev GramTransporter (g₀ : Gℚ) :=
  {u : Aˣ // Commute (Gram u) ((s).underlyingUnit g₀)}

private def gramConjugate {g₀ : Gℚ} (u : GramTransporter D g₀) : Gℚ :=
  (s).conjugateByWithGram g₀ u.val u.property

omit [IsScalarTower ℚ K A] in
private theorem exists_gramConjugate_of_geometricConj (hD : D.IsDivision)
    {g₀ g₁ : Gℚ} (h : (s).IsGeometricallyConjugate g₀ g₁) :
    ∃ u : GramTransporter D g₀, gramConjugate D u = g₁ := by
  obtain ⟨d, hd, hc⟩ := D.exists_conj_commute_of_isGeometricallyConjugate hD h
  have hx : Gram d⁻¹ = ((s).units d * d)⁻¹ := by
    rw [leftGram, units_inv, mul_inv_rev]
  refine ⟨⟨d⁻¹, hx.symm ▸ hc.inv_left⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change d⁻¹⁻¹ * (s).underlyingUnit g₀ * d⁻¹ = (s).underlyingUnit g₁
    rw [inv_inv, hd]
  · exact multiplier_eq_of_isConj_diagonalPoints (AlgebraicClosure ℚ) h

omit [IsScalarTower ℚ K A] in
private theorem local_gram_conjugate_iff (hD : D.IsDivision) {g₀ : Gℚ} (hreg : IsRegularRational D g₀)
    (R : Type) [CommRing R] [Algebra ℚ R] (u v : GramTransporter D g₀) :
    IsConj ((s).diagonalPoints R (gramConjugate D u)) ((s).diagonalPoints R (gramConjugate D v)) ↔
      ∃ (c : Rˣ) (b : (R ⊗[ℚ] A)ˣ), Commute b (extendUnit (F := ℚ) R ((s).underlyingUnit g₀)) ∧
        extendUnit (F := ℚ) R (Gram v.val) =
          scalarUnits c * (extendUnit (F := ℚ) R (Gram u.val) * ((s).baseChange R).leftGram b) := by
  unfold gramConjugate
  rw [diagonalPoints_conjugateByWithGram, diagonalPoints_conjugateByWithGram]
  let τ := (s).baseChange R
  let a : τ.similitudes := (s).diagonalPoints R g₀
  have hg (x : GramTransporter D g₀) :
      Commute (τ.leftGram (extendUnit (F := ℚ) R x.val)) (τ.underlyingUnit a) := by
    change Commute (((s).baseChange R).leftGram (extendUnit (F := ℚ) R x.val))
      (extendUnit (F := ℚ) R ((s).underlyingUnit g₀))
    rw [leftGram_extendUnit]
    exact x.property.map (Units.map
      (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R ⊗[ℚ] A).toMonoidHom)
  have hc := τ.isConj_conjugateByWithGram_iff_mul_norm a
    (regularExtendedUnits_commute D hD hreg R) (hg u) (hg v)
  change IsConj (τ.conjugateByWithGram a (extendUnit (F := ℚ) R u.val) (hg u))
    (τ.conjugateByWithGram a (extendUnit (F := ℚ) R v.val) (hg v)) ↔ _
  refine hc.trans ?_
  change (∃ (c : Rˣ) (b : (R ⊗[ℚ] A)ˣ),
    Commute b (extendUnit (F := ℚ) R ((s).underlyingUnit g₀)) ∧
      ((s).baseChange R).leftGram (extendUnit (F := ℚ) R v.val) =
        scalarUnits c * (((s).baseChange R).leftGram (extendUnit (F := ℚ) R u.val) *
          ((s).baseChange R).leftGram b)) ↔ _
  simp only [leftGram_extendUnit]

private def gramIdentity (g₀ : Gℚ) : GramTransporter D g₀ :=
  ⟨1, by simp [leftGram]⟩

omit [IsScalarTower ℚ K A] in
private theorem baseChange_mul_gramLocal (hD : D.IsDivision) {g₀ : Gℚ} (hreg : IsRegularRational D g₀)
    (R : Type) [CommRing R] [Algebra ℚ R] (u v : GramTransporter D g₀)
    (hv : IsConj ((s).diagonalPoints R g₀) ((s).diagonalPoints R (gramConjugate D v))) :
    ∃ (c : Rˣ) (b : (R ⊗[ℚ] A)ˣ), Commute b (extendUnit (F := ℚ) R ((s).underlyingUnit g₀)) ∧
      extendUnit (F := ℚ) R (Gram u.val * Gram v.val) =
        scalarUnits c * (extendUnit (F := ℚ) R (Gram u.val) * ((s).baseChange R).leftGram b) := by
  have hv' : IsConj ((s).diagonalPoints R (gramConjugate D (gramIdentity D g₀)))
      ((s).diagonalPoints R (gramConjugate D v)) := by
    simpa only [gramConjugate, gramIdentity, conjugateByWithGram_one] using hv
  obtain ⟨c, b, hb, hvb⟩ := (local_gram_conjugate_iff D hD hreg R (gramIdentity D g₀) v).mp hv'
  have he : extendUnit (F := ℚ) R (Gram v.val) = scalarUnits c * ((s).baseChange R).leftGram b := by
    simpa only [gramIdentity, leftGram, units_one, mul_one, extendUnit, _root_.map_one, one_mul] using hvb
  refine ⟨c, b, hb, ?_⟩
  change (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R ⊗[ℚ] A).toMonoidHom)
      (Gram u.val * Gram v.val) = _
  rw [_root_.map_mul]
  change extendUnit (F := ℚ) R (Gram u.val) * extendUnit (F := ℚ) R (Gram v.val) = _
  rw [he, ← mul_assoc, ← (scalarUnits_commute _ _).eq, mul_assoc]

omit [IsScalarTower ℚ K A] in
private theorem baseChange_gramProduct_factor (hD : D.IsDivision) {g₀ : Gℚ} (hreg : IsRegularRational D g₀)
    (R : Type) [CommRing R] [Algebra ℚ R] (u v : GramTransporter D g₀)
    (hv : IsConj ((s).diagonalPoints R g₀) ((s).diagonalPoints R (gramConjugate D v))) :
    ∃ (c : Rˣ) (x : (R ⊗[ℚ] A)ˣ),
      (1 : R) ⊗ₜ[ℚ] ((Gram u.val * Gram v.val : Aˣ) : A) =
        algebraMap R (R ⊗[ℚ] A) (c : R) * x * (s).baseChange R x := by
  obtain ⟨c, b, hb, hm⟩ := baseChange_mul_gramLocal D hD hreg R u v hv
  let x := b * extendUnit (F := ℚ) R u.val
  have hu : Commute (extendUnit (F := ℚ) R (Gram u.val))
      (extendUnit (F := ℚ) R ((s).underlyingUnit g₀)) :=
    u.property.map (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R ⊗[ℚ] A).toMonoidHom)
  have hxu : ((s).baseChange R).leftGram x =
      extendUnit (F := ℚ) R (Gram u.val) * ((s).baseChange R).leftGram b := by
    change ((s).baseChange R).leftGram (b * extendUnit (F := ℚ) R u.val) = _
    rw [leftGram_mul, leftGram_extendUnit,
      (regularExtendedUnits_commute D hD hreg R _ _ hb hu).eq, mul_assoc]
    rfl
  refine ⟨c, x, ?_⟩
  rw [← hxu] at hm
  have h : (1 : R) ⊗ₜ[ℚ] ((Gram u.val * Gram v.val : Aˣ) : A) =
      algebraMap R (R ⊗[ℚ] A) (c : R) * (x * (s).baseChange R x) := congrArg Units.val hm
  rw [← mul_assoc] at h
  exact h

variable [IsScalarTower ℚ E K] [IsScalarTower E K A]

private theorem exists_gramProduct (hD : D.IsDivision) {g₀ : Gℚ} (hreg : IsRegularRational D g₀)
    (u v : GramTransporter D g₀)
    (hr : IsConj (atReal g₀) (atReal (gramConjugate D v)))
    (hf : IsConj (atFinite g₀) (atFinite (gramConjugate D v))) :
    ∃ w : GramTransporter D g₀, ∃ ε : ℚˣ, Gram w.val = scalarUnits ε * (Gram u.val * Gram v.val) := by
  let m := Gram u.val * Gram v.val
  have hsym : (s).units m = m := by
    change (s).units (Gram u.val * Gram v.val) = Gram u.val * Gram v.val
    rw [units_mul, units_leftGram, units_leftGram,
      (regularRationalUnits_commute D hD hreg _ _ u.property v.property).eq]
  let N := harrisFieldNorm D
  let z : Kˣ := Units.map N.toMonoidHom u.val * Units.map N.toMonoidHom v.val
  have hm : harrisFieldNorm D (m : A) = (z : K) * conjugation E K z := by
    change N (((u.val : A) * (s) u.val) * ((v.val : A) * (s) v.val)) =
      (N (u.val : A) * N (v.val : A)) * conjugation E K (N u.val * N v.val)
    simp only [N, SecondKindInvolution.rationalInvolution_apply, _root_.map_mul,
      harrisFieldNorm_involution]
    ring
  obtain ⟨ε, w, hw⟩ := exists_harrisGram_of_localSimilitudes_of_globalNorm D m
    (congrArg Units.val hsym) (baseChange_gramProduct_factor D hD hreg ℝ u v hr)
    (baseChange_gramProduct_factor D hD hreg Af u v hf) z hm
  have hw' : Gram ((s).units w) = scalarUnits ε * m := by
    simpa only [leftGram, units_units] using hw.symm
  refine ⟨⟨(s).units w, ?_⟩, ε, hw'⟩
  rw [hw']
  exact (scalarUnits_commute ε _).mul_left (u.property.mul_left v.property)

private theorem extendUnit_scalar_mul (R : Type) [CommRing R] [Algebra ℚ R] (c : ℚˣ) (x : Aˣ) :
    extendUnit (F := ℚ) R (scalarUnits c * x) =
      scalarUnits (Units.map (algebraMap ℚ R).toMonoidHom c) * extendUnit (F := ℚ) R x := by
  apply Units.ext
  let j : A →ₐ[ℚ] R ⊗[ℚ] A := Algebra.TensorProduct.includeRight
  change j (algebraMap ℚ A (c : ℚ) * (x : A)) =
    algebraMap R (R ⊗[ℚ] A) (algebraMap ℚ R (c : ℚ)) * j (x : A)
  rw [_root_.map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ R]

omit [IsScalarTower ℚ E K] [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem local_conj_gramProduct (hD : D.IsDivision) {g₀ : Gℚ} (hreg : IsRegularRational D g₀)
    (R : Type) [CommRing R] [Algebra ℚ R] (u v w : GramTransporter D g₀)
    {ε : ℚˣ} (hw : Gram w.val = scalarUnits ε * (Gram u.val * Gram v.val))
    (hv : IsConj ((s).diagonalPoints R g₀) ((s).diagonalPoints R (gramConjugate D v))) :
    IsConj ((s).diagonalPoints R (gramConjugate D u)) ((s).diagonalPoints R (gramConjugate D w)) := by
  obtain ⟨c, b, hb, hm⟩ := baseChange_mul_gramLocal D hD hreg R u v hv
  refine (local_gram_conjugate_iff D hD hreg R u w).mpr
    ⟨Units.map (algebraMap ℚ R).toMonoidHom ε * c, b, hb, ?_⟩
  rw [hw, extendUnit_scalar_mul, hm, _root_.map_mul, mul_assoc]

private theorem gramScaleRelation (ε ε' : ℚˣ) (m x y b : Aˣ) :
    (∃ c : ℚˣ, y = scalarUnits c * (x * b)) ↔
      ∃ c : ℚˣ, scalarUnits ε' * (m * y) =
        scalarUnits c * ((scalarUnits ε * (m * x)) * b) := by
  let p : ℚˣ →* Aˣ := scalarUnits
  have hs (c : ℚˣ) : p ε' * (m * (p c * (x * b))) = p (ε' * c) * (m * (x * b)) := by
    rw [_root_.map_mul, ← mul_assoc m, ← (scalarUnits_commute c m).eq]
    simp only [mul_assoc]
    rfl
  have ht (c : ℚˣ) : p c * ((p ε * (m * x)) * b) = p (c * ε) * (m * (x * b)) := by
    simp only [_root_.map_mul, mul_assoc]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨ε' * c * ε⁻¹, ?_⟩
    change p ε' * (m * y) = p (ε' * c * ε⁻¹) * ((p ε * (m * x)) * b)
    rw [hc, hs, ht, inv_mul_cancel_right]
  · rintro ⟨c, hc⟩
    refine ⟨ε'⁻¹ * (c * ε), ?_⟩
    apply mul_left_cancel (a := m)
    apply mul_left_cancel (a := p ε')
    change p ε' * (m * y) = p ε' * (m * (p (ε'⁻¹ * (c * ε)) * (x * b)))
    rw [hs, mul_inv_cancel_left]
    exact hc.trans (ht c)

omit [IsScalarTower ℚ E K] [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem rational_conj_gramProduct_iff (hD : D.IsDivision) {g₀ : Gℚ}
    (hreg : IsRegularRational D g₀) (u v v' w w' : GramTransporter D g₀)
    {ε ε' : ℚˣ} (hw : Gram w.val = scalarUnits ε * (Gram u.val * Gram v.val))
    (hw' : Gram w'.val = scalarUnits ε' * (Gram u.val * Gram v'.val)) :
    IsConj (gramConjugate D v) (gramConjugate D v') ↔
      IsConj (gramConjugate D w) (gramConjugate D w') := by
  unfold gramConjugate
  rw [isConj_conjugateByWithGram_iff_mul_norm _ _ (regularRationalUnits_commute D hD hreg),
    isConj_conjugateByWithGram_iff_mul_norm _ _ (regularRationalUnits_commute D hD hreg), hw, hw']
  constructor <;> rintro ⟨c, b, hb, hc⟩
  · obtain ⟨c', hc'⟩ := (gramScaleRelation ε ε' (Gram u.val) (Gram v.val) (Gram v'.val)
        (Gram b)).mp ⟨c, hc⟩
    exact ⟨c', b, hb, hc'⟩
  · obtain ⟨c', hc'⟩ := (gramScaleRelation ε ε' (Gram u.val) (Gram v.val) (Gram v'.val)
        (Gram b)).mpr ⟨c, hc⟩
    exact ⟨c', b, hb, hc'⟩

private abbrev AdelicFiberRepresentative (g₀ : Gℚ) :=
  {y : Gℚ // IsConj (atReal y) (atReal g₀) ∧ IsConj (atFinite y) (atFinite g₀)}

private abbrev AdelicFiber (g₀ : Gℚ) := D.RationalClassesAtRealAndFinite (atReal g₀) (atFinite g₀)

private def gramFiberEmbedding (hD : D.IsDivision) {g₀ : Gℚ}
    (hreg : IsRegularRational D g₀) (u : GramTransporter D g₀) :
    AdelicFiber D g₀ ↪ AdelicFiber D (gramConjugate D u) := by
  classical
  let t (a : AdelicFiberRepresentative D g₀) :=
    exists_gramConjugate_of_geometricConj D hD
      (D.isGeometricallyConjugate_of_isConj_diagonalPoints ℝ a.property.1.symm)
  let v (a : AdelicFiberRepresentative D g₀) := (t a).choose
  have hv (a : AdelicFiberRepresentative D g₀) : gramConjugate D (v a) = a.val := (t a).choose_spec
  have hreal (a : AdelicFiberRepresentative D g₀) :
      IsConj (atReal g₀) (atReal (gramConjugate D (v a))) := (hv a).symm ▸ a.property.1.symm
  have hfinite (a : AdelicFiberRepresentative D g₀) :
      IsConj (atFinite g₀) (atFinite (gramConjugate D (v a))) := (hv a).symm ▸ a.property.2.symm
  let tr (a : AdelicFiberRepresentative D g₀) :=
    exists_gramProduct D hD hreg u (v a) (hreal a) (hfinite a)
  let w (a : AdelicFiberRepresentative D g₀) := (tr a).choose
  let ε (a : AdelicFiberRepresentative D g₀) := (tr a).choose_spec.choose
  have hw (a : AdelicFiberRepresentative D g₀) :
      Gram (w a).val = scalarUnits (ε a) * (Gram u.val * Gram (v a).val) :=
    (tr a).choose_spec.choose_spec
  let f (a : AdelicFiberRepresentative D g₀) : AdelicFiberRepresentative D (gramConjugate D u) :=
    ⟨gramConjugate D (w a), (local_conj_gramProduct D hD hreg ℝ u (v a) (w a) (hw a) (hreal a)).symm,
      (local_conj_gramProduct D hD hreg Af u (v a) (w a) (hw a) (hfinite a)).symm⟩
  have hc (a b : AdelicFiberRepresentative D g₀) : IsConj a.val b.val ↔ IsConj (f a).val (f b).val := by
    rw [← hv a, ← hv b]
    exact rational_conj_gramProduct_iff D hD hreg u (v a) (v b) (w a) (w b) (hw a) (hw b)
  refine ⟨Quotient.map f (fun a b h => (hc a b).mp h), ?_⟩
  intro a b
  refine Quotient.inductionOn₂ a b fun x y h => ?_
  exact Quotient.sound ((hc x y).mpr (Quotient.exact h))

/-- Two geometrically conjugate regular rational similitudes have equivalent
rational conjugacy fibers over their respective ordinary adelic classes. -/
def regularAdelicFiberEquiv (hD : D.IsDivision) {g₀ g₁ : Gℚ}
    (hreg : IsRegularRational D g₀) (h : (s).IsGeometricallyConjugate g₀ g₁) :
    D.RationalClassesAtRealAndFinite (atReal g₀) (atFinite g₀) ≃
      D.RationalClassesAtRealAndFinite (atReal g₁) (atFinite g₁) := by
  have hreg' := isRegularRational_of_geometricConjugacy D hD h hreg
  have hex := exists_gramConjugate_of_geometricConj D hD h
  have hex' := exists_gramConjugate_of_geometricConj D hD h.symm
  let u := hex.choose
  let v := hex'.choose
  have hu : gramConjugate D u = g₁ := hex.choose_spec
  have hv : gramConjugate D v = g₀ := hex'.choose_spec
  exact (Function.Embedding.antisymm
    (hu ▸ gramFiberEmbedding D hD hreg u) (hv ▸ gramFiberEmbedding D hD hreg' v)).some

theorem relativeHasseMultiplicity_eq_of_geometricConjugacy (hD : D.IsDivision)
    {g₀ g₁ : Gℚ} (hreg : IsRegularRational D g₀) (h : (s).IsGeometricallyConjugate g₀ g₁) :
    relativeHasseMultiplicity D g₀ = relativeHasseMultiplicity D g₁ := by
  rw [← card_regularRationalClassesAtRealAndFinite D hD g₀ hreg,
    ← card_regularRationalClassesAtRealAndFinite D hD g₁
      (isRegularRational_of_geometricConjugacy D hD h hreg)]
  exact Nat.card_congr (regularAdelicFiberEquiv D hD hreg h)

end Langlands.Shimura.PEL.KottwitzPointCount
