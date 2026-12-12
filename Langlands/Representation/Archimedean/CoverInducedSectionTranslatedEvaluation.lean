import Langlands.Representation.Archimedean.CoverInducedSectionFiniteBound

/-!
# Translated evaluation on smooth induced sections

A linear map controlled by finitely many compact derivative norms gives
smooth functions when applied to inverse translates of induced sections.
-/

noncomputable section

namespace Langlands.Archimedean

open Function Filter Multiplicative Langlands.RealReductive
open scoped _root_.Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : P.coverM p →* (W →L[ℂ] W)) {η : P.ComplexDual}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "K" => R.coverMaximalCompact p

/-- Evaluate a linear map on the section translated by the inverse of the argument. -/
def coverTranslatedSectionEvaluation (L : P.inducedSmooth p τ η →ₗ[ℂ] V) :
    P.inducedSmooth p τ η →ₗ[ℂ] (E → V) where
  toFun F g := L (P.inducedSectionLeftTranslate p τ η g⁻¹ F)
  map_add' F F' := funext fun g => by
    rw [map_add, map_add]
    rfl
  map_smul' c F := funext fun g => by
    rw [map_smul, map_smul]
    rfl

variable (hp : IsFiniteCentralCover p) [CompactSpace ↥(R.coverMaximalCompact p)]

/-- A compact right derivative of the translated section, further differentiated
in the translate variable. -/
def coverTranslatedSectionRightWord (v w : List ↥R.lieAlgebra) (F : P.inducedSmooth p τ η) :
    C(E, C(K, W)) :=
  coverTranslatedRightWord R p hp
    (fun u => iteratedRightDerivative (R.coverOneParameter p) u F.val)
    (sectionRightWord_spec p P τ F).1 (sectionRightWord_spec p P τ F).2
    continuous_subtype_val v w

omit [CompactSpace ↥(R.coverMaximalCompact p)] in
private theorem coverTranslatedSectionRightWord_nil (w : List ↥R.lieAlgebra)
    (F : P.inducedSmooth p τ η) (g : E) :
    coverTranslatedSectionRightWord p P τ hp [] w F g =
      coverInducedSectionRightWord p P τ η w (P.inducedSectionLeftTranslate p τ η g⁻¹ F) := by
  let γ := R.coverOneParameter p
  have h (u : List ↥R.lieAlgebra) (x : E) :
      iteratedRightDerivative γ u (P.inducedSectionLeftTranslate p τ η g⁻¹ F).val x =
        iteratedRightDerivative γ u F.val (g * x) := by
    induction u generalizing x with
    | nil =>
      change F.val ((g⁻¹)⁻¹ * x) = F.val (g * x)
      rw [inv_inv]
    | cons X u ih =>
      simp only [iteratedRightDerivative, RealReductive.rightDerivative, ih, mul_assoc]
  ext k
  exact (h w k.val).symm

variable [CompleteSpace V] (L : P.inducedSmooth p τ η →ₗ[ℂ] V)
  (I : Finset (List ↥R.lieAlgebra)) {C : ℝ}
  (hL : ∀ F, ‖L F‖ ≤ C * ‖fun i : I => coverInducedSectionRightWord p P τ η i.val F‖)

include hL in
/-- Finite compact derivative bounds survive differentiation of translated evaluation. -/
theorem coverTranslatedSectionEvaluation_smooth_bound (F : P.inducedSmooth p τ η) :
    IsSmoothAlong (R.coverOneParameter p) (coverTranslatedSectionEvaluation p P τ L F) ∧
      ∀ w g, ‖iteratedRightDerivative (R.coverOneParameter p) w
        (coverTranslatedSectionEvaluation p P τ L F) g‖ ≤
        C * ‖fun i : I => coverTranslatedSectionRightWord p P τ hp w i.val F g‖ := by
  let e : P.inducedSmooth p τ η →ₗ[ℝ] (I → C(K, W)) :=
    (LinearMap.pi fun i : I => coverInducedSectionRightWord p P τ η i.val).restrictScalars ℝ
  let f (g : E) := P.inducedSectionLeftTranslate p τ η g⁻¹ F
  let U (w : List ↥R.lieAlgebra) (g : E) (i : I) := coverTranslatedSectionRightWord p P τ hp w i.val F g
  have h₀ : U [] = e ∘ f := by
    funext g i
    exact coverTranslatedSectionRightWord_nil p P τ hp i.val F g
  have hUc (w : List ↥R.lieAlgebra) : Continuous (U w) :=
    continuous_pi fun i => (coverTranslatedSectionRightWord p P τ hp w i.val F).continuous
  have hUd (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) (g : E) :
      HasDerivAt (fun t : ℝ => U w (g * R.coverOneParameter p X (ofAdd t))) (U (X :: w) g) 0 :=
    hasDerivAt_pi.2 fun i =>
      hasDerivAt_coverTranslatedRightWord R p hp
        (fun u => iteratedRightDerivative (R.coverOneParameter p) u F.val)
        (sectionRightWord_spec p P τ F).1 (sectionRightWord_spec p P τ F).2
        (j := ((↑) : K → E)) continuous_subtype_val X w i.val g
  obtain ⟨D, hD₀, hDc, hDd, hnorm⟩ :=
    exists_derivatives_of_bounded_composition (R.coverOneParameter p) e (L.restrictScalars ℝ)
      hL f U h₀ hUc hUd
  have hD₀' : D [] = coverTranslatedSectionEvaluation p P τ L F := hD₀
  refine ⟨⟨D, hD₀', hDc, hDd⟩, fun w g => ?_⟩
  rw [iteratedRightDerivative_eq_witness _ D hD₀' hDd w]
  exact hnorm w g

private theorem continuous_coverTranslatedSectionRightWord_on_compact
    (v w : List ↥R.lieAlgebra) :
    let : TopologicalSpace ↥(P.inducedSmooth p τ η) := coverInducedSectionTopology p P τ η
    Continuous (fun z : ↥(P.inducedSmooth p τ η) × K =>
      coverTranslatedSectionRightWord p P τ hp v w z.1 z.2.val) := by
  intro
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  apply ContinuousMap.continuous_of_continuous_uncurry
  let A := (↥(P.inducedSmooth p τ η) × K) × K
  let x (z : A) : K := z.1.2 * z.2
  have hx : Continuous x := (continuous_snd.comp continuous_fst).mul continuous_snd
  let D (z : A) (u : List ↥R.lieAlgebra) :=
    iteratedRightDerivative (R.coverOneParameter p) u z.1.1.val
  have hD (u : List ↥R.lieAlgebra) : Continuous (fun z : A => D z u (x z).val) :=
    ((continuous_coverInducedSectionRightWord p P τ η u).comp
      (continuous_fst.comp continuous_fst)).eval hx
  let Ad (X : R.lieAlgebra) (z : A) := R.adjoint (p (z.2.val⁻¹)) X
  have hAd (X) : Continuous (Ad X) :=
    (continuous_coverAdjoint R p hp X).comp (continuous_subtype_val.comp continuous_snd).inv
  change Continuous (fun z : A => D z (v.map (fun X => Ad X z) ++ w) (x z).val)
  simpa only [List.nil_append] using
    continuous_coverRightWords_substitution R p hp D
      (fun z => (sectionRightWord_spec p P τ z.1.1).1)
      (fun z => (sectionRightWord_spec p P τ z.1.1).2) hD Ad hAd v [] w

include hp hL in
set_option maxHeartbeats 600000 in
/-- Translated evaluation is continuous in the compact derivative topologies whenever
its values satisfy the covariance of the target section space. -/
theorem continuous_coverTranslatedSectionMap {Q : ParabolicPair R}
    (σ : Q.coverM p →* (V →L[ℂ] V)) (ζ : Q.ComplexDual)
    (A : P.inducedSmooth p τ η →ₗ[ℂ] Q.inducedSmooth p σ ζ)
    (hA : ∀ F, (A F).val = coverTranslatedSectionEvaluation p P τ L F) :
    Continuous[coverInducedSectionTopology p P τ η, coverInducedSectionTopology p Q σ ζ] A := by
  let S := ↥(P.inducedSmooth p τ η)
  let : TopologicalSpace S := coverInducedSectionTopology p P τ η
  let : IsTopologicalAddGroup S :=
    (isInducing_coverInducedSectionWordMap p P τ η).isTopologicalAddGroup
      (coverInducedSectionWordMap p P τ η)
  apply (continuous_coverInducedSectionTopology_iff p Q σ).mpr
  intro w
  let M := (coverInducedSectionRightWord p Q σ ζ w).comp A
  let U (F : S) : C(K, I → C(K, W)) :=
    ⟨fun k i => coverTranslatedSectionRightWord p P τ hp w i.val F k.val,
      continuous_pi fun i =>
        (coverTranslatedSectionRightWord p P τ hp w i.val F).continuous.comp continuous_subtype_val⟩
  have hU : Continuous U := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_pi fun i => continuous_coverTranslatedSectionRightWord_on_compact p P τ hp w i.val
  have hU₀ : U 0 = 0 := by
    ext k i l
    let u := w.map (fun X => R.adjoint (p (l.val⁻¹)) X) ++ i.val
    change (coverInducedSectionRightWord p P τ η u 0 : C(K, W)) (k * l) = 0
    rw [map_zero]
    rfl
  have hbound (F : S) : ‖M F‖ ≤ max C 0 * ‖U F‖ := by
    refine ((M F).norm_le (mul_nonneg (le_max_right _ _) (norm_nonneg _))).mpr fun k => ?_
    calc
      ‖M F k‖ ≤ C * ‖U F k‖ := by
        change ‖iteratedRightDerivative (R.coverOneParameter p) w (A F).val k.val‖ ≤ _
        rw [hA]
        exact (coverTranslatedSectionEvaluation_smooth_bound p P τ hp L I hL F).2 w k.val
      _ ≤ max C 0 * ‖U F k‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max C 0 * ‖U F‖ :=
        mul_le_mul_of_nonneg_left ((U F).norm_coe_le_norm k) (le_max_right _ _)
  change Continuous M
  refine continuous_of_continuousAt_zero M ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hbound
  have h : Continuous (fun F : S => max C 0 * ‖U F‖) := continuous_const.mul hU.norm
  simpa only [hU₀, norm_zero, mul_zero] using h.continuousAt (x := (0 : S)).tendsto

end Langlands.Archimedean
