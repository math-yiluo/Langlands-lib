import Langlands.Representation.Archimedean.RealLanglandsDominanceTransfer

/-! # Dual matrix coefficients of a common standard quotient -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealLanglandsDominance

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean RealLeviDuality RealLeviDensity
open PartialJacquet JacquetDual RealPrincipalSeriesDuality RealReverseTransfer MatrixCoefficientAnalytic
open RealStrictCharacterLanglandsQuotient

attribute [local instance] measurableSpaceK

private local instance (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

variable {n : ℕ} {ds es : List RealBlock}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
  {A : StdSpace n ds →ₗ[ℂ] V} {B : StdSpace n es →ₗ[ℂ] V}

/-- The compact integral transposes the Lie action with a minus sign. -/
theorem pairDual_lie (ds : List RealBlock) (Y : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (u : DualSpace n ds) (x : StdSpace n ds) :
    pairDual ds (principalSeriesLie ℝ n (dualChar (realPositionCharacter ds)) Y u) x =
      -pairDual ds u (realStandardLie n ds Y x) := by
  induction Y using TensorProduct.inductionOn with
  | tmul z X =>
    rw [pairDual_apply, pairDual_apply, coe_principalSeriesLie_tmul, coe_realStandardLie_tmul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ z]
    rw [integral_const_mul, integral_const_mul,
      integral_rightDerivative_mul (isSignedPower ds) u.2.1
        (mem_kFin_of_mem_stdSpace x.2).1 X, mul_neg]
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY, neg_add]

/-- Dual functions that give equal pairings on vectors with the same quotient image. -/
def QuotientDualRelated (A : StdSpace n ds →ₗ[ℂ] V) (B : StdSpace n es →ₗ[ℂ] V)
    (u : DualSpace n ds) (z : DualSpace n es) : Prop :=
  ∀ x y, A x = B y → pairDual ds u x = pairDual es z y

/-- A finite functional on the quotient represented on one source is represented on the other. -/
theorem exists_quotientDualRelated
    (hA : IsRealStandardIntertwiner n ρ π ds A)
    (hB : IsRealStandardIntertwiner n ρ π es B) (hBs : Function.Surjective B)
    {z : DualSpace n es} (hz : z ∈ annW (LinearMap.ker B)) :
    ∃ u : DualSpace n ds, QuotientDualRelated A B u z := by
  let β := B.quotKerEquivOfSurjective hBs
  have hk : LinearMap.ker B ≤ LinearMap.ker (pairDual es z) :=
    fun x hx => LinearMap.mem_ker.mpr (mem_annW.mp hz x hx)
  let ℓ : Module.Dual ℂ V := ((LinearMap.ker B).liftQ (pairDual es z) hk) ∘ₗ β.symm.toLinearMap
  have hℓ : ∀ x, ℓ (B x) = pairDual es z x := by
    intro x
    change (LinearMap.ker B).liftQ (pairDual es z) hk (β.symm (B x)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hℓfin : FiniteVectors.IsFiniteVector ρ.dual ℓ := by
    have hinj : Function.Injective (dualPull B hB) := by
      intro μ ν e
      refine LinearMap.ext fun v => ?_
      obtain ⟨x, rfl⟩ := hBs v
      exact LinearMap.congr_fun e x
    refine (FiniteVectors.isFiniteVector_map_iff (dualPull B hB) hinj ℓ).mp ?_
    rw [show dualPull B hB ℓ = pairDual es z from LinearMap.ext hℓ]
    exact isFiniteVector_dual_of_equivariant (pairDual es) (pairDual_equivariant es)
      ((isRealGKModule_principalSeries n (dualChar (realPositionCharacter es))).1 z)
  obtain ⟨u, hu⟩ := exists_dualSpace_of_isFiniteVector ds
    (isFiniteVector_dual_of_equivariant (dualPull A hA) (dualPull A hA).isIntertwining hℓfin)
  refine ⟨u, fun x y hxy => ?_⟩
  rw [pairDual_apply, hu]
  change ℓ (A x) = pairDual es z y
  rw [hxy, hℓ]

private theorem related_rep (hA : IsRealStandardIntertwiner n ρ π ds A)
    (hB : IsRealStandardIntertwiner n ρ π es B) {u : DualSpace n ds} {z : DualSpace n es}
    (h : QuotientDualRelated A B u z) (k : Matrix.unitaryGroup (Fin n) ℝ) :
    QuotientDualRelated A B
      (principalSeriesRep ℝ n (dualChar (realPositionCharacter ds)) k u)
      (principalSeriesRep ℝ n (dualChar (realPositionCharacter es)) k z) := by
  intro x y hxy
  rw [pairDual_equivariant, pairDual_equivariant, KFiniteDual.dual_apply_apply,
    KFiniteDual.dual_apply_apply]
  apply h
  rw [hA.map_realStandardRep, hB.map_realStandardRep, hxy]

private theorem related_lie (hA : IsRealStandardIntertwiner n ρ π ds A)
    (hB : IsRealStandardIntertwiner n ρ π es B) {u : DualSpace n ds} {z : DualSpace n es}
    (h : QuotientDualRelated A B u z) (Y : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    QuotientDualRelated A B
      (principalSeriesLie ℝ n (dualChar (realPositionCharacter ds)) Y u)
      (principalSeriesLie ℝ n (dualChar (realPositionCharacter es)) Y z) := by
  intro x y hxy
  rw [pairDual_lie, pairDual_lie]
  congr 1
  apply h
  rw [hA.map_realStandardLie, hB.map_realStandardLie, hxy]

open RealLeviSlices in
/-- The free algebra of a class acts on the ambient dual by the block embeddings. -/
abbrev classLift {c : ℕ} (s : Fin c → ℕ) (i : Fin c) (ds : List RealBlock) :=
  FreeAlgebra.lift ℂ (GKModuleDensity.gens
    (principalSeriesRep ℝ (∑ j, s j) (dualChar (realPositionCharacter ds)))
    (principalSeriesLie ℝ (∑ j, s j) (dualChar (realPositionCharacter ds))) ∘
      Sum.map (embK s i) (embLC s i))

open RealLeviSlices in
/-- The quotient relation is preserved by the common action of a Levi class. -/
theorem related_class_lift {c : ℕ} (s : Fin c → ℕ) (i : Fin c)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin (∑ j, s j)) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {A : StdSpace (∑ j, s j) ds →ₗ[ℂ] V} {B : StdSpace (∑ j, s j) es →ₗ[ℂ] V}
    (hA : IsRealStandardIntertwiner _ ρ π ds A)
    (hB : IsRealStandardIntertwiner _ ρ π es B)
    {u : DualSpace (∑ j, s j) ds} {z : DualSpace (∑ j, s j) es}
    (h : QuotientDualRelated A B u z)
    (a : FreeAlgebra ℂ (Matrix.unitaryGroup (Fin (s i)) ℝ ⊕
      (ℂ ⊗[ℝ] Matrix (Fin (s i)) (Fin (s i)) ℝ))) :
    QuotientDualRelated A B (classLift s i ds a u) (classLift s i es a z) := by
  induction a using FreeAlgebra.induction generalizing u z with
  | grade0 r =>
    simp only [classLift, AlgHom.commutes, Module.algebraMap_end_apply]
    intro x y hxy
    simp only [map_smul, LinearMap.smul_apply, h x y hxy]
  | grade1 g =>
    cases g with
    | inl k =>
      simpa only [classLift, FreeAlgebra.lift_ι_apply, Function.comp_apply, Sum.map_inl,
        GKModuleDensity.gens, Sum.elim_inl] using related_rep hA hB h (embK s i k)
    | inr Y =>
      simpa only [classLift, FreeAlgebra.lift_ι_apply, Function.comp_apply, Sum.map_inr,
        GKModuleDensity.gens, Sum.elim_inr] using related_lie hA hB h (embLC s i Y)
  | mul a b ha hb =>
    simpa only [classLift, map_mul, Module.End.mul_apply] using ha (hb h)
  | add a b ha hb =>
    intro x y hxy
    simp only [classLift, map_add, LinearMap.add_apply, ha h x y hxy, hb h x y hxy]

/-- The compact matrix coefficients of related dual vectors and matching lifts agree. -/
theorem matrixCoefficient_eq_of_quotientDualRelated
    (hA : IsRealStandardIntertwiner n ρ π ds A)
    (hB : IsRealStandardIntertwiner n ρ π es B)
    {u : DualSpace n ds} {z : DualSpace n es} {w : StdSpace n ds} {h : StdSpace n es}
    (hu : QuotientDualRelated A B u z) (hw : A w = B h) (g : Langlands.GeneralLinear n ℝ) :
    ∫ κ, (u : Langlands.GeneralLinear n ℝ → ℂ) ((κ : Langlands.GeneralLinear n ℝ) * g) *
        (w : Langlands.GeneralLinear n ℝ → ℂ) κ ∂haarK n =
      ∫ κ, (z : Langlands.GeneralLinear n ℝ → ℂ) ((κ : Langlands.GeneralLinear n ℝ) * g) *
        (h : Langlands.GeneralLinear n ℝ → ℂ) κ ∂haarK n := by
  let μ := (haarK n).map (toUnitaryGroup n)
  have hmc {a b : Langlands.GeneralLinear n ℝ → ℂ} (ha : Continuous a) (hb : Continuous b)
      (g : Langlands.GeneralLinear n ℝ) :
      MatrixCoefficientAnalytic.matrixCoefficient μ a (b ∘ Unitary.toUnits) g =
        ∫ κ, a ((κ : Langlands.GeneralLinear n ℝ) * g) * b κ ∂haarK n := by
    exact integral_map_toUnitaryGroup ((ha.comp (continuous_id.mul continuous_const)).mul hb)
  let P (a b : Langlands.GeneralLinear n ℝ → ℂ) : Prop :=
    ∃ (u' : DualSpace n ds) (z' : DualSpace n es), QuotientDualRelated A B u' z' ∧ a = u' ∧ b = z'
  have hwc := continuous_of_mem_stdSpace w.2
  have hhc := continuous_of_mem_stdSpace h.2
  have key := matrixCoefficient_eq_of_rel μ _ _
    (isSignedPower ds).dual.eq (isSignedPower es).dual.eq P
    (fun a b ⟨u', z', _, ha, hb⟩ => ⟨ha ▸ u'.2, hb ▸ z'.2⟩)
    (fun k hk a b ⟨u', z', hu', ha, hb⟩ => by
      subst a b
      let k' : Matrix.unitaryGroup (Fin n) ℝ := ⟨(k : Matrix (Fin n) (Fin n) ℝ), hk⟩
      refine ⟨_, _, related_rep hA hB hu' k', ?_, ?_⟩ <;>
        rw [principalSeriesRep_apply_coe, RealReverseTransfer.toUnits_mk])
    (fun X a b ⟨u', z', hu', ha, hb⟩ => by
      subst a b
      refine ⟨_, _, related_lie hA hB hu' (1 ⊗ₜ X), ?_, ?_⟩ <;>
        rw [coe_principalSeriesLie_tmul, one_smul])
    (hwc.comp continuous_unitary_toUnits) (hhc.comp continuous_unitary_toUnits)
    (fun a b ⟨u', z', hu', ha, hb⟩ => by
      subst a b
      rw [hmc (continuous_of_mem_dualSpace u'.2) hwc, hmc (continuous_of_mem_dualSpace z'.2) hhc]
      simpa only [mul_one, ← pairDual_apply] using hu' w h hw)
    _ _ ⟨u, z, hu, rfl, rfl⟩ g
  rwa [hmc (continuous_of_mem_dualSpace u.2) hwc, hmc (continuous_of_mem_dualSpace z.2) hhc] at key

end Langlands.Archimedean.RealLanglandsDominance
