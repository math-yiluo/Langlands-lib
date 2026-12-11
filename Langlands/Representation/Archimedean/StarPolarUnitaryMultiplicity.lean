import Langlands.Representation.Archimedean.StarPolarWeightedAverageRank
import Langlands.Representation.KFiniteDual

/-! # Compact-type multiplicities in star-polar groups -/

noncomputable section

open MeasureTheory Matrix
open Langlands.Group.StarPolarCyclic
open Langlands.HarmonicAnalysis.Distribution.RenardHecke
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

set_option maxHeartbeats 600000 in
/-- The multiplicity of a continuous irreducible type of the unitary preimage of a star-polar
matrix group in an irreducible unitary representation is at most the dimension of the type. -/
theorem finrank_intertwiners_le_of_isStarPolar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ)
    (hρ : Topology.IsEmbedding ρ) (hS : IsStarPolar (Set.range ρ))
    (K : Subgroup G) (hK : K = unitaryPreimage ρ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* E →L[ℂ] E) (hπ : Continuous fun z : G × E => π z.1 z.2)
    (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π)
    (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτc : Continuous τ)
    (hτi : Representation.IsIrreducible (Langlands.KFiniteDual.matrixRep τ)) :
    FiniteDimensional ℂ (intertwiners π K d τ) ∧
      Module.finrank ℂ (intertwiners π K d τ) ≤ d := by
  classical
  let M := intertwiners π K d τ
  change FiniteDimensional ℂ M ∧ Module.finrank ℂ M ≤ d
  by_cases hM : M = ⊥
  · rw [hM]
    exact ⟨inferInstance, by simp⟩
  obtain ⟨T, hT, hT0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hT0 (LinearMap.ext h)
  let v := T x
  have : T2Space G := hρ.t2Space
  have : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  have : SecondCountableTopology G := hρ.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hcompact : IsCompact (K : Set G) := by
    rw [hK, hρ.isCompact_iff]
    change IsCompact (ρ '' (ρ ⁻¹' (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))))
    rw [Set.image_preimage_eq_range_inter]
    exact hS.isCompact_inter_unitary
  have : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let ν : Measure K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := isProbabilityMeasure_haarMeasure_top
  have : ν.IsMulRightInvariant := isMulRightInvariant_of_compact ν
  have : ν.IsInvInvariant := isInvInvariant_of_compact ν
  have hπK : Continuous fun p : K × E => π p.1.val p.2 :=
    hπ.comp (continuous_subtype_val.prodMap continuous_id)
  -- Coordinate conjugation makes the coefficient map complex-linear in the column vector.
  let c : (Fin d → ℂ) →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun z => ⟨fun k => ⟪π k.val (T (star z)), v⟫_ℂ,
          (hπK.comp (continuous_id.prodMk continuous_const)).inner continuous_const⟩
      map_add' := by
        intro z w
        ext k
        simp
      map_smul' := by
        intro a z
        ext k
        simp [star_smul, mul_comm] }
  let P := c.range
  have : FiniteDimensional ℂ P := LinearMap.finiteDimensional_range c
  have hPdim : Module.finrank ℂ P ≤ d := by
    simpa [Module.finrank_pi_fintype] using c.finrank_range_le
  have hP (a : K) (f : P) :
      f.val.comp ⟨fun k => k * a, continuous_id.mul continuous_const⟩ ∈ P := by
    obtain ⟨z, hz⟩ := f.property
    refine ⟨star (τ a *ᵥ star z), ?_⟩
    rw [← hz]
    ext k
    change ⟪π k.val (T (star (star (τ a *ᵥ star z)))), v⟫_ℂ = ⟪π (k.val * a.val) (T (star z)), v⟫_ℂ
    rw [star_star, hT a (star z), map_mul, mul_apply_eq_comp]
  let φ := c (star x)
  have hφ (k : K) : φ k = ⟪π k.val v, v⟫_ℂ := by
    change ⟪π k.val (T (star (star x))), v⟫_ℂ = _
    rw [star_star]
  let Q := compactAverage ν (A := fun k : K => π k.val) hπK φ
  have hQ : Q.adjoint = Q := by
    refine adjoint_compactAverage ν (π.comp K.subtype) hπK (fun k => hu k.val) φ φ fun k => ?_
    calc
      φ k = ⟪π k.val v, v⟫_ℂ := hφ k
      _ = ⟪v, π (k⁻¹ : K).val v⟫_ℂ := by
        rw [← hu k.val v (π (k⁻¹ : K).val v), ← mul_apply_eq_comp, ← map_mul]
        simp only [Subgroup.coe_inv, mul_inv_cancel, map_one, one_apply_eq_self]
      _ = star (φ k⁻¹) := by
        rw [hφ]
        exact (inner_conj_symm (𝕜 := ℂ) v _).symm
  have hQdim := finiteDimensional_range_compactAverage_of_isStarPolar ρ hρ hS K hK ν
    P hP ⟨φ, ⟨star x, rfl⟩⟩ π hπ hu hirr hQ
  have hQv : Q v ≠ 0 := by
    have horbit : Continuous fun k : K => π k.val v := hπK.comp (continuous_id.prodMk continuous_const)
    have hint : Integrable (fun k : K => φ k • π k.val v) ν :=
      (φ.continuous.smul horbit).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hinner : ⟪v, Q v⟫_ℂ = ↑(∫ k : K, ‖⟪v, π k.val v⟫_ℂ‖ ^ 2 ∂ν) := by
      change innerSL ℂ v (∫ k, φ k • π k.val v ∂ν) = _
      rw [← (innerSL ℂ v).integral_comp_comm hint, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      change ⟪v, φ k • π k.val v⟫_ℂ = ↑(‖⟪v, π k.val v⟫_ℂ‖ ^ 2)
      rw [inner_smul_right, hφ, ← inner_conj_symm (π k.val v) v]
      simpa only [Complex.ofReal_pow] using Complex.conj_mul' ⟪v, π k.val v⟫_ℂ
    have hf : Continuous fun k : K => ‖⟪v, π k.val v⟫_ℂ‖ ^ 2 :=
      (continuous_const.inner horbit).norm.pow 2
    have h1 : ‖⟪v, π (1 : K).val v⟫_ℂ‖ ^ 2 ≠ 0 := by
      rw [Subgroup.coe_one, map_one, one_apply_eq_self]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (inner_self_ne_zero.mpr hx))
    have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := ν) hf
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun k => sq_nonneg _) h1
    intro hzero
    rw [hzero, inner_zero_right] at hinner
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hinner.symm)
  -- The same column vector serves for every intertwiner.
  let y := ∫ k : K, φ k • (τ k *ᵥ x) ∂ν
  have hy_apply (S : M) : Q (S.val x) = S.val y := by
    have hc : Continuous fun k : K => τ k *ᵥ x :=
      (Langlands.KFiniteDual.continuous_matrixRep hτc).comp (continuous_id.prodMk continuous_const)
    have hint : Integrable (fun k : K => φ k • (τ k *ᵥ x)) ν :=
      (φ.continuous.smul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ k, φ k • π k.val (S.val x) ∂ν) = S.val.toContinuousLinearMap (∫ k, φ k • (τ k *ᵥ x) ∂ν)
    rw [← S.val.toContinuousLinearMap.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change φ k • π k.val (S.val x) = S.val (φ k • (τ k *ᵥ x))
    rw [map_smul, S.property k x]
  have hy : y ≠ 0 := by
    intro hzero
    apply hQv
    simpa only [hzero, map_zero] using hy_apply ⟨T, hT⟩
  let eval : M →ₗ[ℂ] Q.toLinearMap.range :=
    { toFun := fun S => ⟨S.val y, ⟨S.val x, hy_apply S⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heval : Function.Injective eval := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun S hS => ?_
    have hSy : S.val y = 0 := congrArg Subtype.val hS
    let W : Subrepresentation (Langlands.KFiniteDual.matrixRep τ) :=
      { toSubmodule := S.val.ker
        apply_mem_toSubmodule := by
          intro k z hz
          change S.val (τ k *ᵥ z) = 0
          rw [S.property k z, LinearMap.mem_ker.mp hz, map_zero] }
    have := hτi
    have hW : W = ⊤ := (eq_bot_or_eq_top W).resolve_left fun h => by
      have hyW : y ∈ W := hSy
      rw [h] at hyW
      exact hy ((Submodule.mem_bot ℂ).mp hyW)
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    have hz : z ∈ W := by
      rw [hW]
      exact Submodule.mem_top
    exact hz
  have := hQdim.1
  exact ⟨FiniteDimensional.of_injective eval heval,
    (LinearMap.finrank_le_finrank_of_injective heval).trans (hQdim.2.trans hPdim)⟩

end Langlands.Archimedean
