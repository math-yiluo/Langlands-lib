import Langlands.Representation.RealReductive.CartanRadialDenominator
import Langlands.Representation.RealReductive.CartanSectionDerivatives
import Langlands.Representation.RealReductive.CartanCentralTestBounds
import Langlands.Representation.RealReductive.CompactCartanTestEstimateReductionStatement
import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.CompactOrbitalSmooth
import Langlands.Representation.RealReductive.EllipticRhoDenominatorSmooth
import Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-! # Bounded residual derivatives of compact Cartan test integrals -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000
noncomputable section

open Langlands.Archimedean Langlands.Analysis Langlands.Geometry.Manifold
  Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Filter
  Langlands.QuotientIntegration Langlands.Analysis.SmoothCartesianGerm
open scoped Manifold ContDiff Topology TensorProduct Langlands.Analysis.SmoothCartesianGerm

namespace Langlands.RealReductive

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open RealReductiveGroup CartanRadial
open private orbital_eq_setIntegral from Langlands.Representation.RealReductive.CompactOrbitalSmooth

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (hI : R.IsInnerType)
  {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsEllipticCartan h)
  {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)

include hI hh hP in
private theorem compact_conjugators_chart (x : R.rhoCover h P) (hx : x ∈ R.rhoCoverRegularSet h P)
    (K : Set R.zeroGroup) (hK : IsCompact K) :
    ∃ T : Set R.zeroGroup, IsCompact T ∧ ∀ᶠ y in 𝓝 x.val.1.val,
      ∀ g : R.zeroGroup, g⁻¹ * y * g ∈ K → g ∈ T := by
  have hk : (x.val.1.val : G) ∈ R.maximalCompact :=
    ((cartanSubgroup_eq_cartanCompactPart_of_isEllipticCartan hI hh).le x.val.1.property).2
  obtain ⟨T, hT, ht⟩ := R.exists_isCompact_conjugators hk
    (fun _ => eq_zero_of_fixed_ellipticCartan hI hh hP x.val.1 (fun α hα _ => hx α hα))
    (hK.image (continuous_subtype_val : Continuous (Subtype.val : R.zeroGroup → G)))
  refine ⟨T, hT, ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x.val.1.val).eventually ht] with y hy
  exact fun g hg => hy g ⟨_, hg, rfl⟩

variable (hR : R.IsConnectedRealPoints)
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {μH : Measure (R.cartanSubgroup h)} [μH.IsHaarMeasure] [IsMulRightInvariant μH]
  {ν : Measure (LeftQuotient (R.cartanSubgroup h))}
  (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)

omit [μ.IsHaarMeasure] in
include hI hh hP hR hν in
private theorem compact_integral_chart (x : R.rhoCover h P) (hx : x ∈ R.rhoCoverRegularSet h P)
    (f : R.zeroGroup → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    R.invariantIntegral h P ν f x = R.weylDenominator h P x *
      (((μH.real univ)⁻¹ : ℝ) : ℂ) * ∫ g, f (g⁻¹ * x.val.1.val * g) ∂μ := by
  have : CompactSpace (R.cartanSubgroup h) := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI hh
  obtain ⟨T, hT, ht⟩ := compact_conjugators_chart hI hh hP x hx _ hs
  have hc : Function.support (fun g : R.zeroGroup => f (g⁻¹ * x.val.1.val * g)) ⊆ T :=
    fun g hg => ht.self_of_nhds g (subset_tsupport _ hg)
  rw [invariantIntegral, realRootSign_eq_one_of_isEllipticCartan hh, Complex.ofReal_one, one_mul,
    orbital_eq_setIntegral hR hh.1.1 hν hf x.val.1 hT hc,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun g hg => Classical.byContradiction fun hn => hg (hc hn)), Complex.real_smul, mul_assoc]

local notation "S" => R.zeroReductive hI
local notation "t₀" => R.zeroCartanSubalgebra hI h
local notation "L" => R.radialChartEquiv hI h
local notation "I" => 𝓘(ℝ, RealReductiveGroup.lieAlgebra (R.zeroReductive hI))
local notation "Test" => ManifoldTestFunction I R.zeroGroup
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I R.zeroGroup))
private local instance : ChartedSpace (S).lieAlgebra R.zeroGroup := (S).expChartedSpace
private local instance : LieGroup I ∞ R.zeroGroup := (S).lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) R.zeroGroup := (S).lieGroup _

variable {X : R.zeroCartanSubalgebra hI h}
  (B : (R.zeroReductive hI).CompactCartanSliceBasis (R.zeroCartanSubalgebra hI h) X)

include hI hh hP hR hν in
private theorem test_radial_at (hX : (S).IsRegularElement t₀ X)
    (x : R.rhoCover h P) (hx : x ∈ R.rhoCoverRegularSet h P) :
    (∀ f : Test, ContDiffAt ℝ ∞ (fun Y => R.rhoCoverExtend h P
      (R.invariantIntegral h P ν f.val) (R.rhoCoverCurve h P x.val Y)) 0) ∧
    ∀ (w : List t₀) {l : ℕ} (u : Fin l → List t₀) (z : Fin l → Z),
      wordSymbol w = ∑ j, wordSymbol (u j) * cartanRadialSymbol B.basis
        (B.toWeightBasis.rho ((S).cartanSliceChamber t₀ X)) ((S).cartanSliceEquiv t₀).toLinearEquiv
          (z j) →
      ∀ f : Test, R.rhoCoverIteratedDerivative h P (w.map L) (R.invariantIntegral h P ν f.val) x =
        ∑ j, R.rhoCoverIteratedDerivative h P ((u j).map L)
          (R.invariantIntegral h P ν (rightRegularTestEnvelopingAction (z j).val f).val) x := by
  let ht := R.isCompactCartan_zeroCartanSubalgebra hI hh
  let φ (y : t₀) := x * R.rhoCoverExp hR hh.1 hP (L y)
  let V := φ ⁻¹' R.rhoCoverRegularSet h P
  have hφ : Continuous φ := continuous_const.mul
    ((R.continuous_rhoCoverExp hR hh.1 hP).comp (L).toContinuousLinearEquiv.continuous)
  have hV : IsOpen V := isOpen_rhoCoverRegularSet.preimage hφ
  have h0 : (0 : t₀) ∈ V := by
    change φ 0 ∈ R.rhoCoverRegularSet h P
    simpa only [φ, map_zero, rhoCoverExp_zero hR hh.1 hP, mul_one] using hx
  have hr (y : t₀) (hy : y ∈ V) : (S).IsRegular (x.val.1.val * (S).cartanSlice t₀ y) := by
    rw [← R.radialChart_base hI hR hh hP x y, R.isRegular_zeroReductive_iff]
    exact isRegular_of_mem_rhoCoverRegularSet hR hh.1 hP
      (fun _ ha => R.finrank_cartanRootSpace_eq_one hh.1 ha) (x := φ y) hy
  obtain ⟨m, hm, hz⟩ := B.exists_radial_sections x.val.1.val μ ht (R.zeroReductive_isInnerType hI)
    (R.radialChart_fixes hI x.val.1) hV hr (fun y hy => by
      rw [← R.radialChart_base hI hR hh hP x y]
      exact compact_conjugators_chart hI hh hP (φ y) hy)
  obtain ⟨c, hc⟩ := R.exists_radialChart_denominator hI B hR hh hP hX x
  let k := c * (((μH.real univ)⁻¹ : ℝ) : ℂ)
  have he (f : Test) (y : t₀) (hy : y ∈ V) :
      R.invariantIntegral h P ν f.val (φ y) = k * sectionEvaluation hV (m f) y := by
    rw [compact_integral_chart hI hh hP hR hν (φ y) hy _ f.contMDiff.continuous f.hasCompactSupport,
      hm f y hy]
    unfold φ k
    rw [hc, R.radialChart_base hI hR hh hP]
    ring
  have hd (f : Test) := R.rhoCover_section_derivatives hR hh.1 hP x L hV h0 (m f) k _ (he f)
  refine ⟨fun f => (hd f).1, fun w l u z hw f => ?_⟩
  rw [(hd f).2, hw, Finset.sum_smul, _root_.map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul, hz, (hd _).2]

end RealReductiveGroup

/-- Regularity and reduction to a bounded set of derivative orders for invariant
integrals of compactly supported Schwartz tests on an elliptic Cartan. -/
theorem compactCartanTestRadial : CompactCartanTestRadialStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R hR h hh P hP d μ _ μH _ _ ν hν
  have hI : R.IsInnerType := connectedRealPointsInnerType A G R hR
  let S := R.zeroReductive hI
  let t := R.zeroCartanSubalgebra hI h
  let L := R.radialChartEquiv hI h
  let ht := R.isCompactCartan_zeroCartanSubalgebra hI hh
  obtain ⟨X, hX, -⟩ := S.exists_isDominant_positiveRootsOf ht 0
  obtain ⟨B⟩ := S.nonempty_compactCartanSliceBasis t ht X hX
  have ha := test_radial_at hI hh hP hR hν B hX
  constructor
  · intro f hf x hx
    exact (ha x hx).1 ⟨f.val, R.mem_zero_test hI d f hf⟩
  obtain ⟨l, u, hu⟩ := B.exists_word_expansion ht
  refine ⟨Finset.univ.sup (fun j => (u j).length), fun word s => ?_⟩
  let w := word.map L.symm
  obtain ⟨z, hz⟩ := hu w
  obtain ⟨C, n, i, hi⟩ := R.exists_central_test_bounds hI d (fun j => (z j).val) s
  refine ⟨l, fun j => (u j).map L, fun j => ?_, C, n, i, fun f hf => ?_⟩
  · rw [List.length_map]
    exact Finset.le_sup (f := fun j => (u j).length) (Finset.mem_univ j)
  obtain ⟨g, hg, hb, he⟩ := hi f hf
  refine ⟨g, hg, hb, fun x hx => ?_⟩
  have heq := (ha x hx).2 w u z hz ⟨f.val, R.mem_zero_test hI d f hf⟩
  have hw : w.map L = word := by simp [w, List.map_map, Function.comp_def]
  rw [hw] at heq
  refine heq.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [he j]

end Langlands.RealReductive
