import Langlands.Representation.RealReductive.CartanTubeNeighborhoodStatement
import Langlands.Representation.RealReductive.SplitComponent
import Langlands.Representation.RealReductive.PolarFactors

/-!
# Small Cartan tubes around the maximal compact subgroup: proof

A Casimir form is positive definite on `𝔭`, so the vectors of `𝔭` with a small value of the
form lie in any given neighbourhood of `0`; by compactness of `K` (the tube lemma) the set
`K · exp(𝔭_r)` then lies in any given neighbourhood of `K` for small `|r|`. See the Markdown
file beside this one.
-/

noncomputable section

open Topology

namespace Langlands.RealReductive

set_option autoImplicit false

section BilinForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- The quadratic form `X ↦ β(X, X)` of a bilinear form on a finite-dimensional real
topological vector space is continuous. -/
theorem continuous_bilinForm_apply_self (β : LinearMap.BilinForm ℝ E) :
    Continuous fun X => β X X := by
  let b := Module.finBasis ℝ E
  have h : (fun X => β X X) = fun X => ∑ j, b.coord j X * β X (b j) := by
    funext X
    calc β X X = β X (∑ j, b.repr X j • b j) := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [h]
  exact continuous_finsetSum _ fun j _ =>
    (b.coord j).continuous_of_finiteDimensional.mul (β.flip (b j)).continuous_of_finiteDimensional

/-- Let `β` be a bilinear form on a finite-dimensional real topological vector space, with
`β(X, X) > 0` for the nonzero vectors `X` of a subspace `P`. Every neighbourhood `U` of `0`
contains the vectors `X ∈ P` with `β(X, X) < ε²`, for some `ε > 0`. -/
theorem exists_forall_mem_of_bilinForm_lt_sq (β : LinearMap.BilinForm ℝ E) (P : Submodule ℝ E)
    (hβ : ∀ X ∈ P, X ≠ 0 → 0 < β X X) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ P, β X X < ε ^ 2 → X ∈ U := by
  let e := (Module.finBasis ℝ E).equivFunL
  have hq := continuous_bilinForm_apply_self β
  -- a ball in coordinates whose image lies in `U`
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (0 : Fin (Module.finrank ℝ E) → ℝ) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU'
  -- the vectors of `P` on the sphere of radius `δ` in coordinates form a compact set
  let S : Set E := {X | X ∈ P ∧ ‖e X‖ = δ}
  have hS : IsCompact S := by
    have h1 : IsCompact (e ⁻¹' Metric.sphere 0 δ) :=
      e.toHomeomorph.isCompact_preimage.2 (isCompact_sphere 0 δ)
    have h2 : IsClosed (P : Set E) := P.closed_of_finiteDimensional
    have h3 : S = (P : Set E) ∩ e ⁻¹' Metric.sphere 0 δ := by
      ext X
      simp [S]
    rw [h3]
    exact h1.inter_left h2
  -- the form has a positive lower bound `m` on it
  obtain ⟨m, hm, hmS⟩ : ∃ m : ℝ, 0 < m ∧ ∀ X ∈ S, m ≤ β X X := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨X₀, hX₀, hmin⟩ := hS.exists_isMinOn hne hq.continuousOn
      refine ⟨β X₀ X₀, hβ X₀ hX₀.1 ?_, fun X hX => hmin hX⟩
      rintro rfl
      have h0 := hX₀.2
      rw [map_zero, norm_zero] at h0
      exact hδ.ne h0
  refine ⟨Real.sqrt m, Real.sqrt_pos.2 hm, fun X hX hXm => ?_⟩
  rw [Real.sq_sqrt hm.le] at hXm
  -- by homogeneity, `β(X, X) < m` forces `‖e X‖ < δ`
  have hlt : ‖e X‖ < δ := by
    by_contra hge
    push Not at hge
    have hpos : 0 < ‖e X‖ := hδ.trans_le hge
    have hXne : X ≠ 0 := by
      rintro rfl
      rw [map_zero, norm_zero] at hpos
      exact lt_irrefl _ hpos
    set t := δ / ‖e X‖ with ht
    have ht0 : 0 < t := div_pos hδ hpos
    have ht1 : t ≤ 1 := (div_le_one hpos).2 hge
    have hX' : t • X ∈ S := by
      refine ⟨P.smul_mem t hX, ?_⟩
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_cancel₀ _ hpos.ne']
    have h1 := hmS _ hX'
    have h2 : β (t • X) (t • X) = t * t * β X X := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have h3 := hβ X hX hXne
    have htt : t * t ≤ 1 := by nlinarith
    have h4 : t * t * β X X ≤ β X X := by nlinarith
    linarith
  have hball : e X ∈ Metric.ball (0 : Fin (Module.finrank ℝ E) → ℝ) δ := by
    rwa [Metric.mem_ball, dist_zero_right]
  have hmem := hδU hball
  rwa [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply] at hmem

end BilinForm

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Small Cartan tubes lie in a given neighbourhood of `K`.** -/
theorem cartanTubeNeighborhood (R : RealReductiveGroup 𝔸 G) :
    CartanTubeNeighborhoodStatement R := by
  intro B W hW
  obtain ⟨O, hOo, hKO, hOW⟩ := mem_nhdsSet_iff_exists.1 hW
  have hF : Continuous fun p : G × R.lieAlgebra => p.1 * R.exp p.2 :=
    continuous_fst.mul (R.continuous_exp.comp continuous_snd)
  -- the tube lemma for the compact set `K × {0}`
  obtain ⟨u, v, -, hvo, hKu, h0v, huv⟩ := generalized_tube_lemma R.isCompact_maximalCompact
    (isCompact_singleton (x := (0 : R.lieAlgebra))) (hOo.preimage hF) (by
      rintro ⟨k, X⟩ ⟨hk, hX⟩
      rw [Set.mem_singleton_iff] at hX
      subst hX
      simpa using hKO hk)
  obtain ⟨ε, hε, hεv⟩ := exists_forall_mem_of_bilinForm_lt_sq B.form R.pSpace
    (fun X hX hX0 => B.pos_of_mem_pSpace X hX hX0)
    (hvo.mem_nhds (h0v (Set.mem_singleton 0)))
  refine ⟨ε, hε, fun r hr g hg => ?_⟩
  obtain ⟨k, hk, X, hX, hXr, rfl⟩ := hg
  have hr2 : r ^ 2 < ε ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos hε])
  have hmem := huv (Set.mk_mem_prod (hKu hk) (hεv X hX (hXr.trans_lt hr2)))
  exact hOW hmem

end Langlands.RealReductive
