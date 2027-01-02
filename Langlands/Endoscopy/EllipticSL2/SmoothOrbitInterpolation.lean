import Langlands.Endoscopy.EllipticSL2.AdelicOrbitInterpolation
import Langlands.Endoscopy.EllipticSL2.AdelicTorusInterpolation
import Langlands.Global.AdelicSmoothConvolutionApproximation
import Langlands.Global.AdelicTestFunctionCompactAverage
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonReduction

/-! # Interpolation by smooth adelic test functions -/

noncomputable section
open scoped CategoryTheory.MonObj Topology Pointwise
open AlgebraicGeometry MeasureTheory Set Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2

namespace Langlands.Endoscopy.EllipticSL2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]

namespace ClosedOrbits

variable {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints K G

set_option maxHeartbeats 3000000 in
/-- The centre of a translated nonnegative test can be placed at any adelic point. -/
theorem exists_bump (hG : IsConnectedReductive G) {U : Set A} (hU : IsOpen U)
    {x : A} (hx : x ∈ U) :
    ∃ b : A → ℝ, IsAdelicTestFunction K G (fun u => (b u : ℂ)) ∧
      Function.support b ⊆ U ∧ (∀ y, 0 ≤ b y) ∧ b x ≠ 0 := by
  have hV : (fun y => x * y) ⁻¹' U ∈ 𝓝 (1 : A) :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by change x * 1 ∈ U; rwa [mul_one])
  obtain ⟨V, hv, -, hinv, hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset hV
  obtain ⟨k, hk, hs, hn, hi⟩ := exists_normalizedAdelicTestFunction hG.smoothDimension_spec hv
  have hnz : ∃ y, k y ≠ 0 := by
    by_contra! h
    simp [h] at hi
  obtain ⟨y, hy⟩ := hnz
  have hy' : y⁻¹ ∈ V := by
    have : y⁻¹ ∈ V⁻¹ := by simpa using hs (subset_tsupport k hy)
    rwa [hinv] at this
  let b := fun u => k (y * x⁻¹ * u * 1)
  refine ⟨b, isAdelicTestFunction_comp_mul_mul hG.smoothDimension_spec hk (y * x⁻¹) 1,
    ?_, fun _ => hn _, by simpa [b, mul_assoc] using hy⟩
  intro u hu
  have hu' : y * x⁻¹ * u * 1 ∈ V := hs (subset_tsupport k hu)
  have h := hm (Set.mul_mem_mul hy' hu')
  change x * (y⁻¹ * (y * x⁻¹ * u * 1)) ∈ U at h
  rwa [show x * (y⁻¹ * (y * x⁻¹ * u * 1)) = u by group] at h

variable {I : Type*} {Y : I → Type*} [∀ i, TopologicalSpace (Y i)]
  [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
  {orb : ∀ i, Y i → AdelicGroupPoints K G} {ν : ∀ i, Measure (Y i)} (D : ClosedOrbits orb ν)
  (hG : IsConnectedReductive G)
include D hG

private theorem smooth_single {U : Set A} (hU : IsOpen U) (i : I) (x : Y i) (hx : orb i x ∈ U)
    (c : ℂ) :
    ∃ f : A → ℂ, IsAdelicTestFunction K G f ∧ Function.support f ⊆ U ∧
      (∫ y, f (orb i y) ∂ν i) = c ∧ ∀ j, j ≠ i → ∀ y, f (orb j y) = 0 := by
  let Z := ⋃ j : {j // j ≠ i}, range (orb j.val)
  have hc : IsClosed Z :=
    (D.locallyFinite.comp_injective (Subtype.val_injective (p := fun j => j ≠ i))).isClosed_iUnion
      fun j => (D.embedding j.val).isClosed_range
  have hZ : orb i x ∉ Z := by
    intro hz
    obtain ⟨j, y, hy⟩ := mem_iUnion.mp hz
    exact j.property (D.separate _ _ _ _ hy)
  obtain ⟨b, hb, hs, hn, hp⟩ := exists_bump hG (hU.inter hc.isOpen_compl) ⟨hx,hZ⟩
  have hbc : Continuous b := Complex.continuous_re.comp hb.1.1
  have hbk : HasCompactSupport b := hb.2.1.comp_left (g := Complex.re) rfl
  let := D.positive i
  let := D.finite i
  have hcont := hbc.comp (D.embedding i).continuous
  have hpos : 0 < ∫ y, b (orb i y) ∂ν i :=
    integral_pos_of_integrable_nonneg_nonzero hcont
      (hcont.integrable_of_hasCompactSupport (hbk.comp_isClosedEmbedding (D.embedding i)))
      (fun _ => hn _) (x := x) hp
  let a : ℂ := c / (↑(∫ y, b (orb i y) ∂ν i) : ℂ)
  refine ⟨_, Langlands.TraceFormula.isAdelicTestFunction_const_mul K G hb a, ?_, ?_, ?_⟩
  · intro u hu
    exact (hs (show b u ≠ 0 from fun he => hu (by simp [he]))).1
  · rw [integral_const_mul, integral_complex_ofReal]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
  · intro j hj y
    have hz : b (orb j y) = 0 := Classical.byContradiction fun he =>
      (hs he).2 (mem_iUnion.mpr ⟨⟨j,hj⟩, y, rfl⟩)
    simp [hz]

/-- Smooth interpolation with an open support constraint on a reductive adelic group. -/
theorem exists_smooth_iff {U : Set A} (hU : IsOpen U) (w : I → ℂ) :
    (∃ f : A → ℂ, IsAdelicTestFunction K G f ∧ Function.support f ⊆ U ∧
      ∀ i, (∫ y, f (orb i y) ∂ν i) = w i) ↔
    (Function.support w).Finite ∧ ∀ i, w i ≠ 0 → ∃ y, orb i y ∈ U := by
  classical
  constructor
  · rintro ⟨f, hf, hs, he⟩
    exact (D.exists_test_iff hU w).mp ⟨f, hf.1.1, hf.2.1, hs, he⟩
  · rintro ⟨hw, hit⟩
    let := hw.fintype
    choose x hx using fun i : Function.support w => hit i.val i.property
    choose b hb hu hv hz using fun i : Function.support w =>
      D.smooth_single hG hU i.val (x i) (hx i) (w i.val)
    let f (u : A) := ∑ i, b i u
    refine ⟨f, isAdelicTestFunction_finset_sum Finset.univ b (fun i _ => hb i), ?_, ?_⟩
    · intro u h
      by_contra hn
      exact h (Finset.sum_eq_zero fun i _ => Classical.byContradiction fun h' => hn (hu i h'))
    · intro j
      by_cases hj : w j = 0
      · have he (y : Y j) : f (orb j y) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          exact hz i j (fun e => i.property (e ▸ hj)) y
        simp only [he, integral_zero, hj]
      · let k : Function.support w := ⟨j, hj⟩
        have he (y : Y j) : f (orb j y) = b k (orb j y) := by
          apply Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
          exact fun i _ hi => hz i j (fun e => hi (Subtype.ext e.symm)) y
        simp only [he]
        exact hv k

end ClosedOrbits

variable {p : ∀ E : Quadratics K, Presentation E}

namespace AdelicOrbit
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance : _root_.AlgebraicGeometry.IsAffine (group K).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of K)

variable {T : TraceIndex p} {dg : AdelicVolume K (group K)} (M : OrbitalData T dg)

theorem exists_smooth_iff {U : Set (AdelicGroupPoints K (group K))} (hU : IsOpen U)
    (w : Index T → ℂ) :
    (∃ f : AdelicGroupPoints K (group K) → ℂ, IsAdelicTestFunction K (group K) f ∧
      Function.support f ⊆ U ∧ ∀ i : Index T, M.value f i.1 i.2 = w i) ↔
    (Function.support w).Finite ∧ ∀ i, w i ≠ 0 → ∃ y, orbit M i y ∈ U := by
  have := dg.finiteType
  simp only [value_eq M]
  exact (closedOrbits M).exists_smooth_iff isConnectedReductive_group hU w

theorem exists_smooth (w : Index T → ℂ) (hw : (Function.support w).Finite) :
    ∃ f : AdelicGroupPoints K (group K) → ℂ, IsAdelicTestFunction K (group K) f ∧
      ∀ i : Index T, M.value f i.1 i.2 = w i := by
  obtain ⟨f, hf, -, he⟩ := (exists_smooth_iff M isOpen_univ w).mpr
    ⟨hw, fun i _ => ⟨Quotient.mk _ (1 : AdelicGroupPoints K (group K)), Set.mem_univ _⟩⟩
  exact ⟨f, hf, he⟩

end AdelicOrbit

namespace AdelicTorus
attribute [local instance] affine finiteType

/-- Smooth compact tests on each torus with its own finite adelic invariance subgroups. -/
def SmoothTests (h : TorusFunctions p) : Prop :=
  ∀ E, IsAdelicTestFunction K (schemeTorus (p E).d).toGrp (h E)

theorem SmoothTests.tests {h : TorusFunctions p} (hh : SmoothTests h) : Tests h :=
  fun E => ⟨(hh E).1.1, (hh E).2.1⟩

theorem exists_smooth_iff (E : Quadratics K) (w : RegularPoints (p E).d → ℂ) :
    (∃ h : AdelicGroupPoints K (schemeTorus (p E).d).toGrp → ℂ,
      IsAdelicTestFunction K (schemeTorus (p E).d).toGrp h ∧ ∀ z, h (principal p E z) = w z) ↔
    (Function.support w).Finite := by
  simpa using (closedOrbits p E).exists_smooth_iff (isConnectedReductive_torus (p := p) E)
    isOpen_univ w

theorem exists_smoothTests_iff (w : ∀ E, RegularPoints (p E).d → ℂ) :
    (∃ h : TorusFunctions p, SmoothTests h ∧ ∀ E z, torusValue h E z = w E z) ↔
    ∀ E, (Function.support (w E)).Finite := by
  constructor
  · rintro ⟨h, hc, he⟩
    exact (exists_tests_iff w).mp ⟨h, hc.tests, he⟩
  · intro hw
    choose h hc he using fun E => (exists_smooth_iff (p := p) E (w E)).mpr (hw E)
    exact ⟨h, hc, he⟩

end AdelicTorus
end Langlands.Endoscopy.EllipticSL2
