import Langlands.Representation.RealReductive.KFiniteDistributionIntegralExchange
import Langlands.Representation.RealReductive.FullSliceCompactAverage
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Local central differentiation of conjugation averages -/

set_option autoImplicit false
noncomputable section

open Langlands.Archimedean Langlands.Analysis Langlands.Geometry.Manifold
  Langlands.LinearLieGroup MeasureTheory Set Filter
open scoped Manifold ContDiff Topology TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "Test" => ManifoldTestFunction I G
local notation "D" => rightRegularTestEnvelopingAction (E := R.lieAlgebra) (G := G)

private def conjTest (x : G) (f : Test) : Test :=
  ⟨fun y => f.val (x⁻¹ * y * x),
    f.contMDiff.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const),
    f.hasCompactSupport.comp_homeomorph ((Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight x))⟩

set_option maxHeartbeats 1000000 in
private theorem conjTest_action (u : U) (x : G) (f : Test) :
    D (adjointEnveloping I x u) (R.conjTest x f) = R.conjTest x (D u f) := by
  induction u using InfinitesimalCharacter.envInduction generalizing f with
  | algebraMap c => simp only [AlgHom.commutes, Module.algebraMap_end_apply]; rfl
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, map_add]; rfl
  | mul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply, hb, ha, map_mul]; rfl
  | ι Z =>
    induction Z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, map_add, map_add, LinearMap.add_apply, hz, hw, map_add]; rfl
    | tmul c X =>
      apply Subtype.ext
      funext y
      rw [adjointEnveloping_ι_tmul, rightRegularTestEnvelopingAction_ι_tmul]
      change _ = (D _ f).val (x⁻¹ * y * x)
      rw [rightRegularTestEnvelopingAction_ι_tmul, groupDirectionalValue_rightTranslation I x X
        f.contMDiff, ← groupDirectionalValue_leftTranslation I _ x⁻¹ _ y]
      rfl

private theorem conjCutoff_product (χ f : Test) :
    R.IsProductTest (fun p : G × G => χ.val p.1 * f.val (p.1⁻¹ * p.2 * p.1)) := by
  have : T2Space G := R.t2Space
  refine ⟨contDiff_mul.comp_contMDiff ((χ.contMDiff.comp contMDiff_fst).prodMk_space (f.contMDiff.comp
    ((contMDiff_fst.inv.mul contMDiff_snd).mul contMDiff_fst))), ?_⟩
  let Φ (p : G × G) := (p.1, p.1 * p.2 * p.1⁻¹)
  have hc : Continuous Φ := continuous_fst.prodMk ((continuous_fst.mul continuous_snd).mul
    continuous_fst.inv)
  refine HasCompactSupport.intro ((χ.hasCompactSupport.prod f.hasCompactSupport).image hc) ?_
  intro p hp
  by_contra hn
  apply hp
  refine ⟨(p.1, p.1⁻¹ * p.2 * p.1), ⟨subset_tsupport _ (left_ne_zero_of_mul hn),
    subset_tsupport _ (right_ne_zero_of_mul hn)⟩, ?_⟩
  simp [Φ, mul_assoc]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

private theorem central_cutoff_integral (hI : R.IsInnerType) (z : Subalgebra.center ℂ U)
    (χ f : Test) :
    ∃ q : Test, (∀ y : G, q.val y = ∫ x, χ.val x * f.val (x⁻¹ * y * x) ∂μ) ∧
      ∀ y : G, (D z.val q).val y = ∫ x, χ.val x * (D z.val f).val (x⁻¹ * y * x) ∂μ := by
  let Φ (p : G × G) := χ.val p.1 * f.val (p.1⁻¹ * p.2 * p.1)
  have hΦ : R.IsProductTest Φ := R.conjCutoff_product χ f
  refine ⟨⟨_, hΦ.integral_mem (μ := μ)⟩, fun _ => rfl, fun y => ?_⟩
  have he : IsIntegralExchange μ (R := R) (D z.val) := by
    obtain ⟨u, hu⟩ := R.chartEnvelopingHom_surjective z.val
    rw [← hu]
    exact IsIntegralExchange.envelopingTestAction u
  have hi := he.integral_eq hΦ y
  erw [R.testApply_of_mem (D z.val) (hΦ.integral_mem (μ := μ))] at hi
  refine hi.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  refine (congrFun (R.testApply_of_mem (D z.val) (hΦ.slice_mem x)) y).trans ?_
  change (D z.val (χ.val x • R.conjTest x f)).val y = _
  have hc := R.conjTest_action z.val x f
  rw [adjointEnveloping_fixes_center I (R.hasInnerComplexAdjoint hI) x z.val
    (fun a => ((Subalgebra.mem_center_iff.mp z.property) a).symm)] at hc
  rw [map_smul, hc]
  rfl

/-- When conjugators of points near `b` into a compact set stay in a compact set,
the conjugation average is locally represented by a test, and a given central
derivative is represented by the same averaging procedure on the derived test. -/
theorem exists_local_central_average (hI : R.IsInnerType) (b : G)
    (hb : ∀ K : Set G, IsCompact K → ∃ T : Set G, IsCompact T ∧
      ∀ᶠ y in 𝓝 b, ∀ x : G, x⁻¹ * y * x ∈ K → x ∈ T)
    (z : Subalgebra.center ℂ U) (f : Test) :
    ∃ q : Test, IsConjugationInvariantNear q.val b ∧
      (q.val =ᶠ[𝓝 b] fun y => ∫ x, f.val (x⁻¹ * y * x) ∂μ) ∧
      (D z.val q).val =ᶠ[𝓝 b] fun y => ∫ x, (D z.val f).val (x⁻¹ * y * x) ∂μ := by
  have : T2Space G := R.t2Space
  have : SecondCountableTopology G := R.secondCountableTopology
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let g := D z.val f
  obtain ⟨T, hT, ht⟩ := hb _ (f.hasCompactSupport.union g.hasCompactSupport)
  obtain ⟨t, ht', hTt⟩ := exists_compact_superset hT
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hT.isClosed hTt
  let a : Test := ⟨fun x => (χ x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp χ.contMDiff,
    HasCompactSupport.intro ht' fun x hx => by simp [h0 x hx]⟩
  obtain ⟨q, hq, hz⟩ := R.central_cutoff_integral μ hI z a f
  have hav (u : Test) (hu : tsupport u.val ⊆ tsupport f.val ∪ tsupport g.val) :
      (fun y => ∫ x, a.val x * u.val (x⁻¹ * y * x) ∂μ) =ᶠ[𝓝 b]
        fun y => ∫ x, u.val (x⁻¹ * y * x) ∂μ := by
    filter_upwards [ht] with y hy
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : u.val (x⁻¹ * y * x) = 0
    · rw [h, mul_zero]
    have hx : χ x = 1 := subset_of_mem_nhdsSet h1 (hy x (hu (subset_tsupport _ h)))
    simp [a, hx]
  have hq' := (EventuallyEq.of_eq (funext hq)).trans (hav f subset_union_left)
  refine ⟨q, ?_, hq', (EventuallyEq.of_eq (funext hz)).trans (hav g subset_union_right)⟩
  obtain ⟨s, hs, ho, hb'⟩ := mem_nhds_iff.mp hq'
  refine ⟨s, ho, hb', fun x y hx hy => ?_⟩
  rw [show q.val (y * x * y⁻¹) = _ from hs hy, show q.val x = _ from hs hx]
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using
    integral_mul_left_eq_self (μ := μ) (fun t => f.val (t⁻¹ * x * t)) y⁻¹

end Langlands.RealReductive.RealReductiveGroup
