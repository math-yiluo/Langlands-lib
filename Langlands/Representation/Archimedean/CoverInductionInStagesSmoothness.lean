import Langlands.Representation.Archimedean.CoverInductionInStagesEquivariance
import Langlands.Representation.Archimedean.CoverTranslatedRightWords
import Langlands.Representation.Archimedean.FiniteCoverTopology
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Smoothness of the induction-in-stages map -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Function Filter Multiplicative Langlands.RealReductive
open scoped _root_.Topology

/-- A linear map bounded by a normed coordinate map extends to the closure of
the coordinate range and carries the derivative witnesses into the target. -/
theorem exists_derivatives_of_bounded_composition
    {H ι A B V : Type*} [Group H] [TopologicalSpace H]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (γ : ι → Multiplicative ℝ →* H) (e : A →ₗ[ℝ] B) (J : A →ₗ[ℝ] V)
    {C : ℝ} (hb : ∀ a, ‖J a‖ ≤ C * ‖e a‖)
    (f : H → A) (D : List ι → H → B) (h₀ : D [] = e ∘ f)
    (hc : ∀ w, Continuous (D w))
    (hd : ∀ X w g, HasDerivAt (fun t : ℝ => D w (g * γ X (ofAdd t))) (D (X :: w) g) 0) :
    ∃ D' : List ι → H → V, D' [] = J ∘ f ∧ (∀ w, Continuous (D' w)) ∧
      (∀ X w g, HasDerivAt (fun t : ℝ => D' w (g * γ X (ofAdd t))) (D' (X :: w) g) 0) ∧
      ∀ w g, ‖D' w g‖ ≤ C * ‖D w g‖ := by
  let S := e.range.topologicalClosure
  let q : A →ₗ[ℝ] S := e.codRestrict S
    (fun a => e.range.le_topologicalClosure (e.mem_range_self a))
  have hq : DenseRange q := by
    change DenseRange (Set.inclusion e.range.le_topologicalClosure ∘ Set.rangeFactorization e)
    exact ((denseRange_inclusion_iff e.range.le_topologicalClosure).2 (by rfl)).comp
      Set.rangeFactorization_surjective.denseRange
      (continuous_inclusion e.range.le_topologicalClosure)
  let T : S →L[ℝ] V := J.extendOfNorm q
  have hT (a : A) : T (q a) = J a := LinearMap.extendOfNorm_eq hq ⟨C, hb⟩ a
  have hm (w : List ι) (g : H) : D w g ∈ S := by
    induction w generalizing g with
    | nil =>
        rw [h₀]
        exact (q (f g)).property
    | cons X w ih =>
        refine e.range.isClosed_topologicalClosure.mem_of_tendsto
          (hd X w g).tendsto_slope_zero (Eventually.of_forall fun t => ?_)
        exact S.smul_mem t⁻¹ (S.sub_mem (ih _) (ih _))
  let liftD (w : List ι) (g : H) : S := ⟨D w g, hm w g⟩
  refine ⟨fun w g => T (liftD w g), ?_, ?_, ?_, ?_⟩
  · funext g
    have he : liftD [] g = q (f g) := Subtype.ext (congrFun h₀ g)
    exact (congrArg T he).trans (hT (f g))
  · intro w
    exact T.continuous.comp ((hc w).subtype_mk (hm w))
  · intro X w g
    have h : HasDerivAt (fun t : ℝ => liftD w (g * γ X (ofAdd t))) (liftD (X :: w) g) 0 :=
      hasDerivAt_iff_tendsto_slope_zero.2 (tendsto_subtype_rng.2 (hd X w g).tendsto_slope_zero)
    exact T.hasFDerivAt.comp_hasDerivAt 0 h
  · intro w g
    exact LinearMap.norm_extendOfNorm_apply_le hq C hb (liftD w g)

private theorem iteratedRightDerivative_eq_witness
    {H ι W : Type*} [Group H] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (γ : ι → Multiplicative ℝ →* H) {f : H → W} (D : List ι → H → W) (h₀ : D [] = f)
    (hd : ∀ X w g, HasDerivAt (fun t : ℝ => D w (g * γ X (ofAdd t))) (D (X :: w) g) 0)
    (w : List ι) :
    iteratedRightDerivative γ w f = D w := by
  induction w with
  | nil => exact h₀.symm
  | cons X w ih =>
      funext g
      simpa only [iteratedRightDerivative, RealReductive.rightDerivative, ih] using (hd X w g).deriv

section CompactWords

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E]
  (p : E →* G) (P : ParabolicPair R)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : P.coverM p →* (W →L[ℂ] W))

/-- The canonical right derivative words of a normalized section form a smoothness witness. -/
theorem sectionRightWord_spec {ν : P.ComplexDual} (F : P.inducedSmooth p τ ν) :
    (∀ w, Continuous (iteratedRightDerivative (R.coverOneParameter p) w F.val)) ∧
      ∀ X w g, HasDerivAt
        (fun t : ℝ => iteratedRightDerivative (R.coverOneParameter p) w F.val
          (g * R.coverOneParameter p X (ofAdd t)))
        (iteratedRightDerivative (R.coverOneParameter p) (X :: w) F.val g) 0 := by
  obtain ⟨D, h₀, hc, hd⟩ := F.property.1
  have h := iteratedRightDerivative_eq_witness (R.coverOneParameter p) D h₀ hd
  exact ⟨fun w => h w ▸ hc w, fun X w g => by simpa only [h] using hd X w g⟩

/-- Take a full right derivative word on normalized sections and pull it back
along a continuous map into the cover. -/
def coverInducedSectionRightWordAlong {K : Type*} [TopologicalSpace K] {j : K → E}
    (hj : Continuous j) (ν : P.ComplexDual) (w : List ↥R.lieAlgebra) :
    P.inducedSmooth p τ ν →ₗ[ℂ] C(K, W) where
  toFun F := ⟨fun k => iteratedRightDerivative (R.coverOneParameter p) w F.val (j k),
    ((sectionRightWord_spec p P τ F).1 w).comp hj⟩
  map_add' F F' := by
    let γ := R.coverOneParameter p
    have h (u : List ↥R.lieAlgebra) :
        iteratedRightDerivative γ u (F + F').val =
          iteratedRightDerivative γ u F.val + iteratedRightDerivative γ u F'.val := by
      induction u with
      | nil => rfl
      | cons X u ih =>
          funext g
          simp only [iteratedRightDerivative, RealReductive.rightDerivative, ih, Pi.add_apply, γ]
          exact (((sectionRightWord_spec p P τ F).2 X u g).add
            ((sectionRightWord_spec p P τ F').2 X u g)).deriv
    ext k
    exact congrFun (h w) (j k)
  map_smul' c F := by
    let γ := R.coverOneParameter p
    have h (u : List ↥R.lieAlgebra) :
        iteratedRightDerivative γ u (c • F).val = c • iteratedRightDerivative γ u F.val := by
      induction u with
      | nil => rfl
      | cons X u ih =>
          funext g
          simp only [iteratedRightDerivative, RealReductive.rightDerivative, ih, Pi.smul_apply, γ]
          exact (((sectionRightWord_spec p P τ F).2 X u g).const_smul c).deriv
    ext k
    exact congrFun (h w) (j k)

/-- Take a full right derivative word on normalized sections and then restrict
it to the lifted maximal compact. -/
def coverInducedSectionRightWord (ν : P.ComplexDual) (w : List ↥R.lieAlgebra) :
    P.inducedSmooth p τ ν →ₗ[ℂ] C(R.coverMaximalCompact p, W) :=
  coverInducedSectionRightWordAlong p P τ continuous_subtype_val ν w

end CompactWords

end Langlands.Archimedean

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Multiplicative

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (h : P.IsMinimalRefinement S)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : S.coverM p →* (W →L[ℂ] W)) (hp : IsFiniteCentralCover p)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

local notation "T" => zeroLeviRefinement h
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "τLevi" => τ.comp (coverMRefinementInclusion p h)
local notation "K" => P.zeroLevi.coverMaximalCompact q

/-- A compact Levi derivative word of a translated restriction, differentiated
in the translate variable along an ambient word. -/
def refinedLeviTranslatedRightWord [CompactSpace ↥(P.zeroLevi.coverMaximalCompact
      (subgroupCover p P.zeroLeviSubgroup))]
    {η : (T).ComplexDual} (ν : P.ComplexDual) (v : List ↥R.lieAlgebra)
    (w : List ↥P.zeroLevi.lieAlgebra) (F : S.inducedSmooth p τ (refinementParameter h η ν)) :
    C(E, C(K, W)) :=
  coverTranslatedRightWord R p hp (fun u => iteratedRightDerivative (R.coverOneParameter p) u F.val)
    (sectionRightWord_spec p S τ F).1 (sectionRightWord_spec p S τ F).2
    (j := fun k : K => k.val.val) (continuous_subtype_val.comp continuous_subtype_val)
    v (w.map P.zeroLeviLieInclusion)

set_option maxHeartbeats 1000000 in
/-- The induced function is smooth, and each right derivative satisfies the same
bound in terms of the differentiated Levi coordinates. -/
theorem refinedLeviSectionQuotient_smooth_bound [CompactSpace ↥(P.zeroLevi.coverMaximalCompact
      (subgroupCover p P.zeroLeviSubgroup))]
    {η : (T).ComplexDual} (ν : P.ComplexDual)
    (J : (T).inducedSmooth q τLevi η →ₗ[ℂ] V)
    (I : Finset (List ↥P.zeroLevi.lieAlgebra)) {C : ℝ}
    (hJ : ∀ F, ‖J F‖ ≤ C * ‖fun i : I => coverInducedSectionRightWord q T τLevi η i.val F‖)
    (F : S.inducedSmooth p τ (refinementParameter h η ν)) :
    IsSmoothAlong (R.coverOneParameter p) (refinedLeviSectionQuotient p h τ hp ν J F) ∧
      ∀ w g, ‖iteratedRightDerivative (R.coverOneParameter p) w
        (refinedLeviSectionQuotient p h τ hp ν J F) g‖ ≤
        C * ‖fun i : I => refinedLeviTranslatedRightWord p h τ hp ν w i.val F g‖ := by
  let e : (T).inducedSmooth q τLevi η →ₗ[ℝ] (I → C(K, W)) :=
    (LinearMap.pi fun i : I => coverInducedSectionRightWord q T τLevi η i.val).restrictScalars ℝ
  let f (g : E) := restrictRefinedSectionToLevi p h τ hp η ν g F
  let D := fun w => iteratedRightDerivative (R.coverOneParameter p) w F.val
  obtain ⟨hc, hd⟩ := sectionRightWord_spec p S τ F
  let U (w : List ↥R.lieAlgebra) (g : E) (i : I) : C(K, W) :=
    refinedLeviTranslatedRightWord p h τ hp ν w i.val F g
  have hLevi (g : E) (w : List ↥P.zeroLevi.lieAlgebra) :
      iteratedRightDerivative (P.zeroLevi.coverOneParameter q) w (f g).val =
        fun l => D (w.map P.zeroLeviLieInclusion) (g * l.val) := by
    refine iteratedRightDerivative_eq_witness (P.zeroLevi.coverOneParameter q)
      (fun w l => D (w.map P.zeroLeviLieInclusion) (g * l.val)) rfl ?_ w
    intro X v l
    simpa only [List.map_cons, Subgroup.coe_mul, ← mul_assoc, P.coe_zeroLevi_coverOneParameter p hp]
      using hd (P.zeroLeviLieInclusion X) (v.map P.zeroLeviLieInclusion) (g * l.val)
  have h₀ : U [] = e ∘ f := by
    funext g i
    ext k
    exact (congrFun (hLevi g i.val) k.val).symm
  have hUc (w : List ↥R.lieAlgebra) : Continuous (U w) :=
    continuous_pi fun i => (refinedLeviTranslatedRightWord p h τ hp ν w i.val F).continuous
  have hUd (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) (g : E) :
      HasDerivAt (fun t : ℝ => U w (g * R.coverOneParameter p X (ofAdd t))) (U (X :: w) g) 0 :=
    hasDerivAt_pi.2 fun i =>
      hasDerivAt_coverTranslatedRightWord R p hp D hc hd
        (j := fun k : K => k.val.val) (continuous_subtype_val.comp continuous_subtype_val)
        X w (i.val.map P.zeroLeviLieInclusion) g
  obtain ⟨D', hD₀, hDc, hDd, hnorm⟩ :=
    exists_derivatives_of_bounded_composition (R.coverOneParameter p) e (J.restrictScalars ℝ)
      hJ f U h₀ hUc hUd
  have hD₀' : D' [] = refinedLeviSectionQuotient p h τ hp ν J F := hD₀
  refine ⟨⟨D', hD₀', hDc, hDd⟩, fun w g => ?_⟩
  rw [iteratedRightDerivative_eq_witness (R.coverOneParameter p) D' hD₀' hDd w]
  exact hnorm w g

/-- Applying a Levi map bounded by a finite tuple of compact derivative norms
to translated restrictions gives a smooth function on the ambient cover. -/
theorem refinedLeviSectionQuotient_smooth [CompactSpace ↥(P.zeroLevi.coverMaximalCompact
      (subgroupCover p P.zeroLeviSubgroup))]
    {η : (T).ComplexDual} (ν : P.ComplexDual)
    (J : (T).inducedSmooth q τLevi η →ₗ[ℂ] V)
    (I : Finset (List ↥P.zeroLevi.lieAlgebra)) {C : ℝ}
    (hJ : ∀ F, ‖J F‖ ≤ C * ‖fun i : I => coverInducedSectionRightWord q T τLevi η i.val F‖)
    (F : S.inducedSmooth p τ (refinementParameter h η ν)) :
    IsSmoothAlong (R.coverOneParameter p) (refinedLeviSectionQuotient p h τ hp ν J F) :=
  (refinedLeviSectionQuotient_smooth_bound p h τ hp ν J I hJ F).1

/-- A bounded Levi intertwiner induces a linear map of normalized smooth
sections at the corresponding parameters. -/
def refinedLeviInducedMap [CompactSpace ↥(P.zeroLevi.coverMaximalCompact
      (subgroupCover p P.zeroLeviSubgroup))]
    {η : (T).ComplexDual} (ν : P.ComplexDual)
    (σ : P.coverM p →* (V →L[ℂ] V))
    (J : (T).inducedSmooth q τLevi η →ₗ[ℂ] V)
    (I : Finset (List ↥P.zeroLevi.lieAlgebra)) {C : ℝ}
    (hB : ∀ F, ‖J F‖ ≤ C * ‖fun i : I => coverInducedSectionRightWord q T τLevi η i.val F‖)
    (hJ : ∀ (l : P.zeroLeviSubgroup.comap p) F,
      J ((T).inducedSectionLeftTranslate q τLevi η l F) = σ (show P.coverM p from l) (J F)) :
    S.inducedSmooth p τ (refinementParameter h η ν) →ₗ[ℂ] P.inducedSmooth p σ ν :=
  (refinedLeviSectionQuotient p h τ hp ν J).codRestrict (P.inducedSmooth p σ ν) fun F =>
    ⟨refinedLeviSectionQuotient_smooth p h τ hp ν J I hB F,
      refinedLeviSectionQuotient_equivariant p h τ hp σ J hJ F⟩

end Langlands.RealReductive.ParabolicPair
