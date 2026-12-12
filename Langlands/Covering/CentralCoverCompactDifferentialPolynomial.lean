import Langlands.Covering.CentralCoverSmoothLevelAction
import Langlands.Covering.CentralCoverCompactCoordinateEstimate
import Langlands.Covering.CentralCoverCompactProfiles
import Langlands.Automorphic.GroupSchemeCompactDifferentialPolynomial

/-! # The polynomial of compact tangent squares on a covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Geometry.Manifold Langlands.Automorphic.UniformGrowthReduction

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
  {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "H" => infiniteSubgroupPreimage π Kinf
local notation "B" => coverSmoothLevel π L
local notation "IG" => 𝓘(ℝ, smoothModel F d)
local notation "act" => coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL

include hπ in
private theorem exists_coverCompactCurve {c : ℝ → Ai}
    (hc : ContinuousAt c 0) (h0 : c 0 = 1) (hK : ∀ t, c t ∈ Kinf) :
    ∃ b : ℝ → H, Tendsto (fun t => (b t : E)) (𝓝 0) (𝓝 1) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), π (b t : E) = ofInfinite F G (c t) := by
  obtain ⟨o, ho, hπo⟩ := hπ.isCoveringMap.isLocalHomeomorph (1 : E)
  have ho₁ : o (1 : E) = 1 := (congrFun hπo 1).symm.trans (map_one π)
  have ht₁ : 1 ∈ o.target := ho₁ ▸ o.map_source ho
  have hi₁ : o.symm 1 = 1 := by rw [← ho₁, o.left_inv ho]
  let a (t : ℝ) := ofInfinite F G (c t)
  have ha : Tendsto a (𝓝 0) (𝓝 1) := by
    change Tendsto ((ofInfinite F G) ∘ c) _ _
    exact ((ofInfinite F G).continuous.tendsto' 1 1 (map_one (ofInfinite F G))).comp (h0 ▸ hc.tendsto)
  have hProj (t : ℝ) (ht : a t ∈ o.target) : π (o.symm (a t)) = a t :=
    (congrFun hπo _).trans (o.right_inv ht)
  let b (t : ℝ) : H :=
    if ht : a t ∈ o.target then
      ⟨o.symm (a t), ⟨c t, hK t, (hProj t ht).symm⟩⟩
    else 1
  have he : (fun t => o.symm (a t)) =ᶠ[𝓝 (0 : ℝ)] fun t => (b t : E) := by
    filter_upwards [ha (o.open_target.mem_nhds ht₁)] with t ht
    change a t ∈ o.target at ht
    rw [show (b t : E) = o.symm (a t) by simp only [b, dite_eq_left ht]]
  refine ⟨b, ?_, ?_⟩
  · have hs : Tendsto (fun t => o.symm (a t)) (𝓝 0) (𝓝 1) := by
      change Tendsto (o.symm ∘ a) (𝓝 0) (𝓝 1)
      simpa only [hi₁] using (o.continuousAt_symm ht₁).tendsto.comp ha
    exact hs.congr' he
  · filter_upwards [ha (o.open_target.mem_nhds ht₁)] with t ht
    change a t ∈ o.target at ht
    rw [show (b t : E) = o.symm (a t) by simp only [b, dite_eq_left ht]]
    exact hProj t ht

private theorem hasDerivAt_coverCompactCurve (X : smoothModel F d) (c : ℝ → Ai) (h0 : c 0 = 1) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    ContMDiff 𝓘(ℝ) IG ∞ c → mfderiv 𝓘(ℝ) IG c 0 1 = X →
    ∀ (b : ℝ → H), Tendsto (fun t => (b t : E)) (𝓝 0) (𝓝 1) →
    (∀ᶠ t in 𝓝 (0 : ℝ), π (b t : E) = ofInfinite F G (c t)) →
    ∀ (f : B) (x : E),
      HasDerivAt (fun t => f.val (x * (b t : E)))
        ((act (coverDirectionalEnveloping hsmooth X) f).val x) 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  intro hc hX b hb hbπ f x
  let hf := isSmoothFunction_of_coverSmoothLevel hL f
  obtain ⟨s, hs⟩ := hf.2.1 x
  have he : (fun t => f.val (x * (b t : E))) =ᶠ[𝓝 (0 : ℝ)] s.val ∘ c := by
    filter_upwards [hb hs, hbπ] with t ht htp
    exact ht (c t) htp
  rw [coverSmoothLevelEnvelopingAction_apply, coverEnvelopingValue_of_slice hcalc hπ hf _ hs]
  change HasDerivAt _ ((plotSmoothEnvelopingAction F G hsmooth hcalc
    (coverDirectionalEnveloping hsmooth X) s).val 1) 0
  rw [coverDirectionalEnveloping, plotSmoothEnvelopingAction_real_generator]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hsm := (isPlotSmooth_iff_contMDiff F G hsmooth _).mp s.property
  have hsc := contMDiff_iff_contDiff.mp (hsm.comp hc)
  have h := (hsc.differentiable (by simp) 0).hasFDerivAt.hasDerivAt
  convert h using 1
  have hfc : mvfderiv 𝓘(ℝ) (s.val ∘ c) 0 = fderiv ℝ (s.val ∘ c) 0 := mvfderiv_eq_fderiv
  rw [plotSmoothDifferential_apply]
  simp only [one_mul, ← hfc]
  exact ((mvfderiv_comp_apply_of_eq 0 (hsm.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) h0 1).trans (congrArg (mvfderiv IG s.val 1) hX)).symm

/-- Fixed finite-dimensional compact profiles give a uniform polynomial for
the sum of squares in the compact tangent directions. -/
def CoverCompactDifferentialPolynomialStatement : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hsmooth
  ∀ {n : ℕ} (X : Fin n → smoothModel F d) (I : Finset (Fin n)) (W : Submodule ℂ (H → ℂ)),
    FiniteDimensional ℂ W →
    (∀ j ∈ I, ∃ c : ℝ → Ai, ContMDiff 𝓘(ℝ) IG ∞ c ∧ c 0 = 1 ∧
      (∀ t, c t ∈ Kinf) ∧ mfderiv 𝓘(ℝ) IG c 0 1 = X j) →
    ∃ p : Polynomial ℂ, p.Monic ∧ ∀ f : B, HasCoverCompactProfiles Kinf W f.val →
      Polynomial.aeval (act ((2 : ℂ) • ∑ j ∈ I, coverDirectionalEnveloping hsmooth (X j) ^ 2)) p f = 0

set_option maxHeartbeats 850000 in
theorem coverCompactDifferentialPolynomial :
    CoverCompactDifferentialPolynomialStatement hπ Kinf hL hsmooth hcalc := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  intro n X I W hW hCurve
  choose c hc h0 hcH hcX using hCurve
  choose b hb hbπ using fun j hj => exists_coverCompactCurve hπ Kinf (hc j hj).continuous.continuousAt
    (h0 j hj) (hcH j hj)
  let : FiniteDimensional ℂ W := hW
  let W' := rightCompactProfileHull H W
  let S := (functionsWithCompactProfiles H W').comap (coverSmoothLevel π L).subtype
  let P (x : E) : B →ₗ[ℂ] (H → ℂ) :=
    (rightCompactProfile H x).comp (coverSmoothLevel π L).subtype
  have hS (f : B) : f ∈ S ↔ ∀ x, P x f ∈ W' := mem_functionsWithCompactProfiles H W' f.val
  let D (j : Fin n) : Module.End ℂ B := act (coverDirectionalEnveloping hsmooth (X j))
  have hd (j : Fin n) (hj : j ∈ I) (f : B) (x : E) (k : H) :
      HasDerivAt (fun t => P x f (k * b j hj t)) (P x (D j f) k) 0 := by
    have h := hasDerivAt_coverCompactCurve hπ Kinf hL hsmooth hcalc (X j) (c j hj) (h0 j hj)
      (hc j hj) (hcX j hj) (b j hj) (hb j hj) (hbπ j hj) f (x * k.val)
    change HasDerivAt (fun t => f.val (x * ((k * b j hj t : H) : E)))
      ((D j f).val (x * k.val)) 0
    simpa only [Subgroup.coe_mul, mul_assoc] using h
  have hD (j : Fin n) (hj : j ∈ I) (f : B) (hf : f ∈ S) : D j f ∈ S :=
    (hS _).mpr fun x => mem_of_hasDerivAt LinearMap.id Function.injective_id W'
      (fun t k => P x f (k * b j hj t))
      (fun t => rightTranslate_mem_rightCompactProfileHull H W (b j hj t) ((hS f).mp hf x))
      (P x (D j f)) (hd j hj f x)
  have hDeq (j : Fin n) (hj : j ∈ I) (f g : B) (he : P 1 f = P 1 g) :
      P 1 (D j f) = P 1 (D j g) := by
    funext k
    apply (hd j hj f 1 k).unique
    have hcurve : (fun t => P 1 f (k * b j hj t)) = fun t => P 1 g (k * b j hj t) := by rw [he]
    exact hcurve ▸ hd j hj g 1 k
  let T : Module.End ℂ B := (2 : ℂ) • ∑ j ∈ I, D j ^ 2
  have hT (f : B) (hf : f ∈ S) : T f ∈ S := by
    simp only [T, LinearMap.smul_apply, LinearMap.sum_apply, pow_two, Module.End.mul_apply]
    exact S.smul_mem _ (S.sum_mem fun j hj => hD j hj _ (hD j hj f hf))
  have hTeq (f g : B) (he : P 1 f = P 1 g) : P 1 (T f) = P 1 (T g) := by
    simp only [T, LinearMap.smul_apply, LinearMap.sum_apply, pow_two, Module.End.mul_apply,
      map_smul, map_sum]
    exact congrArg ((2 : ℂ) • ·) (Finset.sum_congr rfl fun j hj => hDeq j hj _ _ (hDeq j hj f g he))
  let T₀ : Module.End ℂ S := T.restrict hT
  let R : S →ₗ[ℂ] (H → ℂ) := (P 1).comp S.subtype
  let e := R.rangeRestrict
  have hrange : LinearMap.range R ≤ W' := by
    rintro _ ⟨f, rfl⟩
    exact (hS _).mp f.property 1
  let : FiniteDimensional ℂ (LinearMap.range R) := Submodule.finiteDimensional_of_le hrange
  obtain ⟨s, hs⟩ := e.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr R.surjective_rangeRestrict)
  let A : Module.End ℂ (LinearMap.range R) := (e.comp T₀).comp s
  have hInter (f : S) : e (T₀ f) = A (e f) := by
    have he : e (s (e f)) = e f := LinearMap.congr_fun hs (e f)
    exact Subtype.ext (hTeq _ _ (congrArg Subtype.val he.symm))
  let p := minpoly ℂ A
  refine ⟨p, minpoly.monic (Algebra.IsIntegral.isIntegral A), fun f hf => ?_⟩
  have hTdef : act ((2 : ℂ) • ∑ j ∈ I, coverDirectionalEnveloping hsmooth (X j) ^ 2) = T := by
    simp only [map_smul, map_sum, map_pow, T, D]
  rw [hTdef]
  have hfS : f ∈ S := (hS f).mpr fun x => rightCompactProfile_mem_hull H W hf x
  have hOne (v : B) (hv : v ∈ S) : (Polynomial.aeval T p v).val 1 = 0 := by
    let v₀ : S := ⟨v, hv⟩
    have he := endomorphism_aeval_intertwine e T₀ A hInter p v₀
    rw [show Polynomial.aeval A p = 0 from minpoly.aeval ℂ A, LinearMap.zero_apply] at he
    have h := congrArg (fun w : LinearMap.range R => w.val (1 : H)) he
    change ((Polynomial.aeval T₀ p v₀ : S).val).val (1 * (1 : H).val) = 0 at h
    rw [one_mul, Subgroup.coe_one, restrict_aeval_apply T S hT] at h
    exact h
  apply Subtype.ext
  funext x
  let tr := coverSmoothLevelLeftTranslation (π := π) (L := L) x
  have htrD (j : Fin n) (g : B) : tr (D j g) = D j (tr g) :=
    (coverSmoothLevelEnvelopingAction_leftTranslation hπ hsmooth hcalc hL _ g x).symm
  have htr (g : B) : tr (T g) = T (tr g) := by
    simp only [T, LinearMap.smul_apply, LinearMap.sum_apply, pow_two, Module.End.mul_apply,
      map_smul, map_sum, htrD]
  have hxf : tr f ∈ S := (hS _).mpr fun y => by
    have he := (hS _).mp hfS (x * y)
    change (fun k : H => f.val ((x * y) * k.val)) ∈ W' at he
    change (fun k : H => f.val (x * (y * k.val))) ∈ W'
    simpa only [mul_assoc] using he
  have h := hOne (tr f) hxf
  rw [← endomorphism_aeval_intertwine tr T T htr p f] at h
  change (Polynomial.aeval T p f).val (x * 1) = 0 at h
  change (Polynomial.aeval T p f).val x = 0
  simpa only [mul_one] using h

end Langlands.Covering.CentralCover
