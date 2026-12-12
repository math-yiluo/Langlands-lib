import Langlands.Representation.RealReductive.GlobalizationUniqueness

/-! # Isometric intertwiners out of a unitary globalization -/

noncomputable section
set_option autoImplicit false

open scoped Topology InnerProductSpace TensorProduct
open Filter Set

namespace Langlands.RealReductive

open RealReductiveGroup Langlands.Analysis Langlands.Analysis.OperatorExp

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {b : Langlands.InvariantPositiveForm ρ}

/-- Let `(H₁, e₁)` be a unitary globalization of an admissible `(𝔤_ℂ, K)`-module `(ρ, π)` with a
positive definite invariant form `b` that is skew under `𝔤`. Let `H₂` be a unitary Hilbert
representation and `j₂ : V → H₂` a linear map carrying `b` to the inner product, `ρ(k)` to
`H₂(k)` for `k ∈ K`, and `π(1 ⊗ X)` to the derivative of `H₂` along `X ∈ 𝔤`. Then `e₁ x ↦ j₂ x`
extends to a linear isometry `U : H₁ → H₂` with `U H₁(g) = H₂(g) U` for every `g ∈ G`. -/
theorem IsUnitaryGlobalization.exists_linearIsometry_intertwiner (hGK : R.IsGKModule ρ π)
    (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ)
    (hb : ∀ (Y : R.lieAlgebra) (x y : V),
      b.inner (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y + b.inner x (π ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0)
    {H₁ : HilbertRepresentation.{v, w} G} {e₁ : V ≃ₗ[ℂ] harishChandraSpace R H₁.toFrechet}
    (h₁ : IsUnitaryGlobalization R ρ π b H₁ e₁)
    (H₂ : HilbertRepresentation.{v, w₂} G) (hH₂ : H₂.IsUnitary) (j₂ : V →ₗ[ℂ] H₂.Space)
    (hj₂ : ∀ x y : V, ⟪j₂ x, j₂ y⟫_ℂ = b.inner x y)
    (hj₂K : ∀ (k : R.maximalCompact) (x : V), H₂.action (k : G) (j₂ x) = j₂ (ρ k x))
    (hj₂L : ∀ (X : R.lieAlgebra) (x : V),
      HasLieDerivativeFrechet R H₂.toFrechet X (j₂ x) (j₂ (π ((1 : ℂ) ⊗ₜ[ℝ] X) x))) :
    ∃ U : H₁.Space →ₗᵢ[ℂ] H₂.Space,
      (∀ (g : G) (y : H₁.Space), U (H₁.action g y) = H₂.action g (U y)) ∧
      ∀ x : V, U (harishChandraMap H₁ e₁ x) = j₂ x := by
  set j₁ := harishChandraMap H₁ e₁ with hj₁
  have hn : ∀ x : V, ‖j₂ x‖ = ‖j₁ x‖ := fun x =>
    norm_eq_of_inner_self_eq ((hj₂ x x).trans (h₁.inner_harishChandraMap x x).symm)
  set U : H₁.Space →ₗᵢ[ℂ] H₂.Space :=
    j₂.extendOfIsometry (denseRange_harishChandraMap H₁ e₁) hn with hU
  have hUj : ∀ x : V, U (j₁ x) = j₂ x := fun x =>
    LinearMap.extendOfIsometry_eq _ _ _ x
  -- the factorial bound, transported from the completion of `V` to `H₂`
  obtain ⟨c, hc, hfb⟩ := UnitaryCompletion.exists_factorialBound b hGK hadm hb
  have hbound : FactorialBound (j₂.restrictScalars ℝ) (realOp (UnitaryCompletion.lieOp R π)) c := by
    intro v
    obtain ⟨C, hC⟩ := hfb v
    refine ⟨C, fun n Z => ?_⟩
    have heq : ‖(j₂.restrictScalars ℝ) (word (realOp (UnitaryCompletion.lieOp R π)) Z v)‖ =
        ‖(FormCompletion.embed b.toInnerProductCore).restrictScalars ℝ
          (word (realOp (UnitaryCompletion.lieOp R π)) Z v)‖ :=
      norm_eq_of_inner_self_eq ((hj₂ _ _).trans
        (FormCompletion.inner_embed b.toInnerProductCore _ _).symm)
    rw [heq]
    exact hC n Z
  -- intertwining along one-parameter subgroups
  have hexp : ∀ (X : R.lieAlgebra) (u : V),
      U (H₁.action (R.exp X) (j₁ u)) = H₂.action (R.exp X) (j₂ u) := by
    intro X u
    set D : ℝ → V → H₂.Space := fun s u =>
      U (H₁.action (R.exp (s • X)) (j₁ u)) - H₂.action (R.exp (s • X)) (j₂ u) with hD
    have hDd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u,
        HasDerivAt (fun s => D s u) (D s (realOp (UnitaryCompletion.lieOp R π) X u)) s := by
      intro s _ u
      have hd₁ := hasDerivAt_action_exp_smul H₁ (h₁.hasLieDerivativeFrechet X u) s
      have hd₂ := hasDerivAt_action_exp_smul H₂ (hj₂L X u) s
      have hU₁ := ((U.toContinuousLinearMap).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd₁
      exact hU₁.sub hd₂
    have hD0 : ∀ u, D 0 u = 0 := by
      intro u
      simp only [hD, zero_smul, R.exp_zero, map_one, one_apply_eq_self, hUj, sub_self]
    have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, ‖D s u‖ ≤ 2 * ‖(j₂.restrictScalars ℝ) u‖ := by
      intro s _ u
      calc ‖D s u‖ ≤ ‖U (H₁.action (R.exp (s • X)) (j₁ u))‖ +
            ‖H₂.action (R.exp (s • X)) (j₂ u)‖ := norm_sub_le _ _
        _ = 2 * ‖(j₂.restrictScalars ℝ) u‖ := by
          rw [LinearIsometry.norm_map, HilbertRepresentation.norm_action_of_isUnitary h₁.1,
            HilbertRepresentation.norm_action_of_isUnitary hH₂, LinearMap.restrictScalars_apply,
            ← hn u, two_mul]
    have h0 := eq_zero_of_hasDerivAt_op_global hc.le hbound D hDd hD0 zero_le_two hM 1
      ⟨zero_le_one, le_rfl⟩ u
    rw [hD] at h0
    simpa only [one_smul, sub_eq_zero] using h0
  -- intertwining on the image of `V`, through the Cartan decomposition
  have hV : ∀ (g : G) (u : V), U (H₁.action g (j₁ u)) = H₂.action g (U (j₁ u)) := by
    intro g u
    rw [← GlobalizationGroupLaw.exp_polarPart_mul R g, map_mul, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp,
      h₁.action_harishChandraMap, hexp, hUj, hj₂K]
  refine ⟨U, fun g y => ?_, hUj⟩
  refine (denseRange_harishChandraMap H₁ e₁).induction_on y ?_ (hV g)
  exact isClosed_eq (U.continuous.comp (H₁.action g).continuous)
    ((H₂.action g).continuous.comp U.continuous)

end Langlands.RealReductive
