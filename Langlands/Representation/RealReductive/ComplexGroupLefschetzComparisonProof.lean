import Langlands.Representation.RealReductive.ComplexGroupLefschetzComparisonStatement
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # Proof of the matrix group comparisons for Lefschetz functions -/

noncomputable section

namespace Langlands.RealReductive

open Filter Function Langlands.LinearLieGroup Langlands.Shimura
  Langlands.Shimura.ClozelRealPlace MeasureTheory Set
open scoped ContDiff Manifold _root_.Topology

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u w

private theorem units_smooth_extension
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup 𝔸ˣ]
    (R : RealReductiveGroup 𝔸 𝔸ˣ) (hR : ∀ g, R.toUnits g = g)
    {φ : 𝔸ˣ → ℂ}
    (hφ : letI := moduleNormedRing 𝔸
          letI := moduleNormedAlgebra 𝔸
          letI := R.expChartedSpace
          ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ φ)
    (hc : HasCompactSupport φ) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    ∃ F : 𝔸 → ℂ, ContDiff ℝ ∞ F ∧ ∀ g : 𝔸ˣ, F (g : 𝔸) = φ g := by
  classical
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have hL (X : 𝔸) : X ∈ R.lieAlgebra := R.mem_lieAlgebra.mpr fun t =>
    ⟨expUnit 𝔸 (t • X), by rw [hR, coe_expUnit]⟩
  let lift : 𝔸 →ₗ[ℝ] R.lieAlgebra :=
    (LinearMap.id : 𝔸 →ₗ[ℝ] 𝔸).codRestrict R.lieAlgebra.toSubmodule hL
  have hexp (X : 𝔸) : (R.exp (lift X) : 𝔸) = NormedSpace.exp X := by
    rw [← hR (R.exp (lift X)), R.coe_toUnits_exp]
    rfl
  let F : 𝔸 → ℂ := fun a =>
    if a ∈ range (Units.val : 𝔸ˣ → 𝔸) then φ (invFun Units.val a) else 0
  have hF (g : 𝔸ˣ) : F (g : 𝔸) = φ g := by
    change (if (g : 𝔸) ∈ range (Units.val : 𝔸ˣ → 𝔸) then
      φ (invFun Units.val (g : 𝔸)) else 0) = φ g
    rw [ite_eq_left (mem_range_self g), leftInverse_invFun Units.val_injective g]
  refine ⟨F, contDiff_iff_contDiffAt.mpr fun a => ?_, hF⟩
  by_cases ha : a ∈ range (Units.val : 𝔸ˣ → 𝔸)
  · obtain ⟨g, rfl⟩ := ha
    let m : 𝔸 → 𝔸 := fun x => (↑(g⁻¹ : 𝔸ˣ) : 𝔸) * x
    have hm : ContDiff ℝ ∞ m := contDiff_const.mul contDiff_id
    have hm₀ : m (g : 𝔸) = 1 := g.inv_val
    let E := expPartialHomeomorph 𝔸
    have h₀ : m (g : 𝔸) ∈ E.target := hm₀ ▸ one_mem_expPartialHomeomorph_target 𝔸
    have hlog : ContDiffAt ℝ ∞ E.symm (m (g : 𝔸)) :=
      (contDiffOn_expPartialHomeomorph_symm 𝔸).contDiffAt (E.open_target.mem_nhds h₀)
    let p : 𝔸 → R.lieAlgebra := fun x => lift (E.symm (m x))
    have hp : ContDiffAt ℝ ∞ p (g : 𝔸) :=
      lift.toContinuousLinearMap.contDiff.contDiffAt.comp _ (hlog.comp _ hm.contDiffAt)
    have hp₀ : p (g : 𝔸) = 0 := by
      change lift (E.symm (m (g : 𝔸))) = 0
      rw [hm₀, expPartialHomeomorph_symm_one, map_zero]
    have hφg := R.contMDiffAt_iff_contDiffAt_mul_exp.mp (hφ g)
    rw [← hp₀] at hφg
    refine (hφg.comp (g : 𝔸) hp).congr_of_eventuallyEq ?_
    filter_upwards [hm.continuous.continuousAt (E.open_target.mem_nhds h₀)] with x hx
    have hval : ((g * R.exp (p x) : 𝔸ˣ) : 𝔸) = x := by
      change m x ∈ E.target at hx
      rw [Units.val_mul, hexp]
      change (g : 𝔸) * E (E.symm (m x)) = x
      rw [E.right_inv hx]
      change (g : 𝔸) * (g.inv * x) = x
      rw [← mul_assoc, g.val_inv, one_mul]
    change F x = φ (g * R.exp (p x))
    exact (congrArg F hval).symm.trans (hF (g * R.exp (p x)))
  · let S : Set 𝔸 := Units.val '' tsupport φ
    have hS : IsClosed S := (hc.image Units.continuous_val).isClosed
    have hmem : a ∈ Sᶜ := fun h => ha (image_subset_range _ _ h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hS.isOpen_compl.mem_nhds hmem] with x hx
    by_cases h : x ∈ range (Units.val : 𝔸ˣ → 𝔸)
    · obtain ⟨g, rfl⟩ := h
      rw [hF]
      by_contra hg
      exact hx (mem_image_of_mem Units.val (subset_tsupport _ hg))
    · exact ite_eq_right h

/-- Matrix-entry test functions and Haar measures on the full group. -/
theorem complexGroupLefschetzComparison : ComplexGroupLefschetzComparisonStatement.{w} := by
  intro n R hR hdag
  have hK : R.maximalCompact = (compactInvolution n).unitary := by
    ext g
    rw [R.mem_maximalCompact_iff_cartanUnits, R.cartanUnits_apply, hR]
    have hdagU : R.dagger.units g = (compactInvolution n).units g := Units.ext (hdag (g : MatrixAlgebra n))
    rw [hdagU]
    change ((compactInvolution n).units g)⁻¹ = g ↔ g = (compactInvolution n).units g⁻¹
    rw [AlgebraInvolution.units_inv]
    exact eq_comm
  refine ⟨hK, ?_, ?_, ?_⟩
  · intro φ hφ hc
    obtain ⟨F, hF, hFeq⟩ := units_smooth_extension R hR hφ hc
    let := moduleNormedRing (MatrixAlgebra n)
    let := moduleNormedAlgebra (MatrixAlgebra n)
    let coords : (Fin n → Fin n → ℂ) →ₗ[ℝ] MatrixAlgebra n :=
      { toFun := fun A _ => Matrix.of A
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨hc, F ∘ coords, hF.comp coords.toContinuousLinearMap.contDiff, fun g => ?_⟩
    rw [← hFeq g]
    congr 1
  · intro φ hφ
    unfold IsBiFinite
    rw [← hK]
    exact (Submodule.fg_iff_finiteDimensional _).mp hφ
  · intro μG hμG
    let e : (⊤ : Subgroup (ComplexGroup n)) ≃* ComplexGroup n := Subgroup.topEquiv
    have he : Continuous e := continuous_subtype_val
    have hei : Continuous e.symm := continuous_id.subtype_mk _
    let eh : (⊤ : Subgroup (ComplexGroup n)) ≃ₜ ComplexGroup n := ⟨e.toEquiv, he, hei⟩
    let em := eh.toMeasurableEquiv
    let μ := μG.map em.symm
    have hhaar : μ.IsHaarMeasure := e.symm.isHaarMeasure_map μG hei he
    have hμ : μ.map em = μG := MeasurableEquiv.map_map_symm em
    refine ⟨μ, hhaar, hμ, fun V φ I c => ?_⟩
    constructor
    · rintro ⟨T, hT, hTc, hTx⟩
      refine ⟨T, hT, hTc, fun x => ?_⟩
      rw [← hμ, integrable_map_equiv em, integral_map_equiv em]
      exact hTx x
    · rintro ⟨T, hT, hTc, hTx⟩
      refine ⟨T, hT, hTc, fun x => ?_⟩
      have hx := hTx x
      rw [← hμ, integrable_map_equiv em, integral_map_equiv em] at hx
      exact hx

end Langlands.RealReductive
