import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.GlobalizationExistence
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw

/-!
# Uniqueness of the unitary globalization

Two unitary globalizations `(H₁, e₁)` and `(H₂, e₂)` of an admissible `(𝔤_ℂ, K)`-module `(ρ, π)`
with a positive definite invariant form `b` that is skew under `𝔤` are unitarily equivalent by an
isomorphism compatible with `e₁` and `e₂` (`exists_unitary_intertwiner`).

The proof:
* the images `e₁ V` and `e₂ V` are the smooth `K`-finite vectors, which are dense
  (`dense_harishChandraSpace`), and both carry `b` to the inner product, so `e₁ x ↦ e₂ x` extends
  to a unitary isomorphism `U` (`LinearEquiv.extendOfIsometry`);
* `U` intertwines `H₁(k)` and `H₂(k)` on `e₁ V` for `k ∈ K`;
* for `X ∈ 𝔤` the difference `D(s) u = U H₁(exp sX) e₁ u − H₂(exp sX) e₂ u` satisfies
  `D(0) = 0`, `D'(s) u = D(s) (π(1 ⊗ X) u)` and `‖D(s) u‖ ≤ 2 ‖e₂ u‖`; since the words in the
  operators `π(1 ⊗ Y)` grow at most factorially in the norm of `b`
  (`UnitaryCompletion.exists_factorialBound`), uniqueness for this linear differential equation
  (`OperatorExp.eq_zero_of_hasDerivAt_op_global`) gives `D = 0`;
* every `g ∈ G` is `exp Y · k` with `Y ∈ 𝔭`, `k ∈ K` (Cartan decomposition), so `U` intertwines
  `H₁(g)` and `H₂(g)` on `e₁ V`, hence everywhere by density and continuity.

This replaces the appeal to the analyticity of `K`-finite matrix coefficients in Wallach 1988,
Theorem 3.4.11 (printed pp. 85–86), by the differential equation along one-parameter subgroups.
-/

noncomputable section
set_option autoImplicit false

open scoped Topology InnerProductSpace TensorProduct
open Filter Set

namespace Langlands.RealReductive

open RealReductiveGroup Langlands.Analysis Langlands.Analysis.OperatorExp

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Vectors with the same inner product with themselves have the same norm. -/
theorem norm_eq_of_inner_self_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {x : E} {y : F}
    (h : ⟪x, x⟫_ℂ = ⟪y, y⟫_ℂ) : ‖x‖ = ‖y‖ := by
  have h' : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

omit [IsTopologicalGroup G] in
/-- A unitary Hilbert representation preserves norms. -/
theorem HilbertRepresentation.norm_action_of_isUnitary {H : HilbertRepresentation.{v, w} G}
    (hH : H.IsUnitary) (g : G) (y : H.Space) : ‖H.action g y‖ = ‖y‖ :=
  norm_eq_of_inner_self_eq (hH g y y)

/-- Along a one-parameter subgroup a Lie derivative at the identity propagates to every time: if
`z` is the Lie derivative of `y` along `X`, then `t ↦ H(exp tX) y` has derivative `H(exp sX) z`
at every `s`. -/
theorem hasDerivAt_action_exp_smul (H : HilbertRepresentation.{v, w} G) {X : R.lieAlgebra}
    {y z : H.Space} (h : HasLieDerivativeFrechet R H.toFrechet X y z) (s : ℝ) :
    HasDerivAt (fun t : ℝ => H.action (R.exp (t • X)) y) (H.action (R.exp (s • X)) z) s := by
  have h0 : HasDerivAt (fun t : ℝ => H.action (R.exp (t • X)) y) z (s - s) := by
    rw [sub_self, hasDerivAt_iff_tendsto_slope]
    refine h.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
    show t⁻¹ • (H.action (R.exp (t • X)) y - y) = _
    rw [slope_def_module, sub_zero, zero_smul, R.exp_zero, map_one,
      one_apply_eq_self]
  have h1 := ((H.action (R.exp (s • X))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (HasDerivAt.comp_sub_const s s h0)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show H.action (R.exp (t • X)) y = H.action (R.exp (s • X)) (H.action (R.exp ((t - s) • X)) y)
  rw [← mul_apply_eq_comp, ← map_mul, ← R.exp_add_smul, add_sub_cancel]

section Uniqueness

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {b : Langlands.InvariantPositiveForm ρ}

/-- The map `V → H` underlying a linear isomorphism `e` of `V` onto the smooth `K`-finite vectors
of a Hilbert representation `H`. -/
def harishChandraMap (H : HilbertRepresentation.{v, w} G)
    (e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet) : V →ₗ[ℂ] H.Space where
  toFun x := (e x : H.toFrechet.Space)
  map_add' x y := by
    rw [map_add]
    rfl
  map_smul' c x := by
    rw [map_smul]
    rfl

theorem harishChandraMap_apply (H : HilbertRepresentation.{v, w} G)
    (e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet) (x : V) :
    harishChandraMap H e x = (e x : H.toFrechet.Space) :=
  rfl

/-- The image of `V` in a unitary globalization is dense. -/
theorem denseRange_harishChandraMap (H : HilbertRepresentation.{v, w} G)
    (e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet) : DenseRange (harishChandraMap H e) := by
  refine (dense_harishChandraSpace R H.toFrechet).mono ?_
  intro y hy
  refine ⟨e.symm ⟨y, hy⟩, ?_⟩
  rw [harishChandraMap_apply, LinearEquiv.apply_symm_apply]

namespace IsUnitaryGlobalization

variable {H : HilbertRepresentation.{v, w} G} {e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet}

theorem inner_harishChandraMap (h : IsUnitaryGlobalization R ρ π b H e) (x y : V) :
    ⟪harishChandraMap H e x, harishChandraMap H e y⟫_ℂ = b.inner x y :=
  h.2.2.2 x y

theorem action_harishChandraMap (h : IsUnitaryGlobalization R ρ π b H e)
    (k : R.maximalCompact) (x : V) :
    H.action (k : G) (harishChandraMap H e x) = harishChandraMap H e (ρ k x) :=
  (h.2.1 k x).symm

/-- In a unitary globalization `e (π(1 ⊗ X) x)` is the Lie derivative of `e x` along `X`. -/
theorem hasLieDerivativeFrechet (h : IsUnitaryGlobalization R ρ π b H e) (X : R.lieAlgebra)
    (x : V) :
    HasLieDerivativeFrechet R H.toFrechet X (harishChandraMap H e x)
      (harishChandraMap H e (π ((1 : ℂ) ⊗ₜ[ℝ] X) x)) := by
  rw [harishChandraMap_apply, harishChandraMap_apply, h.2.2.1 X x]
  exact (((mem_smoothVectorsFrechet_iff R H.toFrechet _).1 (e x).2.2) []).1 X

end IsUnitaryGlobalization

/-- **Uniqueness of the unitary globalization.** Two unitary globalizations `(H₁, e₁)` and
`(H₂, e₂)` of an admissible `(𝔤_ℂ, K)`-module with a positive definite invariant form `b` that is
skew under `𝔤` are related by a unitary isomorphism `U` with `U H₁(g) = H₂(g) U` for `g ∈ G` and
`U (e₁ x) = e₂ x` for `x ∈ V`. -/
theorem exists_unitary_intertwiner (hGK : R.IsGKModule ρ π)
    (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ)
    (hb : ∀ (Y : R.lieAlgebra) (x y : V),
      b.inner (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y + b.inner x (π ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0)
    (H₁ H₂ : HilbertRepresentation.{v, w} G)
    (e₁ : V ≃ₗ[ℂ] harishChandraSpace R H₁.toFrechet)
    (e₂ : V ≃ₗ[ℂ] harishChandraSpace R H₂.toFrechet)
    (h₁ : IsUnitaryGlobalization R ρ π b H₁ e₁) (h₂ : IsUnitaryGlobalization R ρ π b H₂ e₂) :
    ∃ U : H₁.Space ≃ₗᵢ[ℂ] H₂.Space,
      (∀ (g : G) (y : H₁.Space), U (H₁.action g y) = H₂.action g (U y)) ∧
      ∀ x : V, U ((e₁ x : H₁.toFrechet.Space) : H₁.Space) =
        ((e₂ x : H₂.toFrechet.Space) : H₂.Space) := by
  set j₁ := harishChandraMap H₁ e₁ with hj₁
  set j₂ := harishChandraMap H₂ e₂ with hj₂
  have hn : ∀ x : V, ‖j₂ (LinearEquiv.refl ℂ V x)‖ = ‖j₁ x‖ := fun x =>
    norm_eq_of_inner_self_eq ((h₂.inner_harishChandraMap x x).trans
      (h₁.inner_harishChandraMap x x).symm)
  set U : H₁.Space ≃ₗᵢ[ℂ] H₂.Space := (LinearEquiv.refl ℂ V).extendOfIsometry j₁ j₂
    (denseRange_harishChandraMap H₁ e₁) (denseRange_harishChandraMap H₂ e₂) hn with hU
  have hUj : ∀ x : V, U (j₁ x) = j₂ x := fun x =>
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ hn x
  -- the factorial bound, transported from the completion of `V` to `H₂`
  obtain ⟨c, hc, hfb⟩ := UnitaryCompletion.exists_factorialBound b hGK hadm hb
  have hbound : FactorialBound (j₂.restrictScalars ℝ) (realOp (UnitaryCompletion.lieOp R π)) c := by
    intro v
    obtain ⟨C, hC⟩ := hfb v
    refine ⟨C, fun n Z => ?_⟩
    have heq : ‖(j₂.restrictScalars ℝ) (word (realOp (UnitaryCompletion.lieOp R π)) Z v)‖ =
        ‖(FormCompletion.embed b.toInnerProductCore).restrictScalars ℝ
          (word (realOp (UnitaryCompletion.lieOp R π)) Z v)‖ :=
      norm_eq_of_inner_self_eq ((h₂.inner_harishChandraMap _ _).trans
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
      have hd₂ := hasDerivAt_action_exp_smul H₂ (h₂.hasLieDerivativeFrechet X u) s
      have hU₁ := ((U.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
        ).hasFDerivAt.comp_hasDerivAt s hd₁
      exact hU₁.sub hd₂
    have hD0 : ∀ u, D 0 u = 0 := by
      intro u
      simp only [hD, zero_smul, R.exp_zero, map_one, one_apply_eq_self, hUj, sub_self]
    have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, ‖D s u‖ ≤ 2 * ‖(j₂.restrictScalars ℝ) u‖ := by
      intro s _ u
      calc ‖D s u‖ ≤ ‖U (H₁.action (R.exp (s • X)) (j₁ u))‖ +
            ‖H₂.action (R.exp (s • X)) (j₂ u)‖ := norm_sub_le _ _
        _ = 2 * ‖(j₂.restrictScalars ℝ) u‖ := by
          rw [LinearIsometryEquiv.norm_map, HilbertRepresentation.norm_action_of_isUnitary h₁.1,
            HilbertRepresentation.norm_action_of_isUnitary h₂.1, LinearMap.restrictScalars_apply,
            ← hn u, LinearEquiv.refl_apply, two_mul]
    have h0 := eq_zero_of_hasDerivAt_op_global hc.le hbound D hDd hD0 zero_le_two hM 1
      ⟨zero_le_one, le_rfl⟩ u
    rw [hD] at h0
    simpa only [one_smul, sub_eq_zero] using h0
  -- intertwining on the image of `V`, through the Cartan decomposition
  have hV : ∀ (g : G) (u : V), U (H₁.action g (j₁ u)) = H₂.action g (U (j₁ u)) := by
    intro g u
    rw [← GlobalizationGroupLaw.exp_polarPart_mul R g, map_mul, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp,
      h₁.action_harishChandraMap, hexp, hUj, h₂.action_harishChandraMap]
  refine ⟨U, fun g y => ?_, hUj⟩
  refine (denseRange_harishChandraMap H₁ e₁).induction_on y ?_ (hV g)
  exact isClosed_eq (U.continuous.comp (H₁.action g).continuous)
    ((H₂.action g).continuous.comp U.continuous)

end Uniqueness

end Langlands.RealReductive
