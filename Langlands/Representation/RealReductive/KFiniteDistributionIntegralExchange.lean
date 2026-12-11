import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral
import Langlands.Geometry.Manifold.ProductGroupDirectional
import Langlands.Analysis.BoundarylessManifoldWeightedIntegral

/-!
# The distributions of `R(𝔤, K)` commute with integrals of smooth families

Let `μ` be a measure on `G` (Borel σ-algebra) that is finite on compact sets. For a smooth
compactly supported function `Φ` on `G × G` (`IsProductTest`), the integral
`y ↦ ∫ Φ(x, y) dμ(x)` is a test function (`IsProductTest.integral_mem`), by differentiation under
the integral sign (`contMDiff_integral_of_dominated_invariantDerivatives`).

An operator `T` of `C_c^∞(G)` satisfies `IsIntegralExchange μ T` when it enlarges topological
supports at most by right multiplication by `K`, acts on the second variable of such `Φ`
without leaving the class, and commutes with integration in the first variable:
`∫ (T Φ(x, ·))(y) dμ(x) = (T (∫ Φ(x, ·) dμ(x)))(y)`. This holds for the identity, the invariant
derivatives, the `K`-averages `densityOperator h` (Fubini on `G × K`) and the transports
`σ.transport`, and is stable under sums, scalar multiples and products; hence every element of
`R.kFiniteDistributionAlgebra` satisfies it
(`IsIntegralExchange.of_mem_kFiniteDistributionAlgebra`).

`testApply T f` is the value `T f` when `f` is a test function and `0` otherwise, so that
`distributionPairing T f = testApply T f 1`.
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Langlands.LinearLieGroup Langlands.Geometry.Manifold MeasureTheory Set
  Filter
open scoped Manifold ContDiff Pointwise _root_.Topology TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [Group M] [IsTopologicalGroup M]
  [LieGroup J ∞ M]

omit [LieGroup J ∞ M] in
/-- The invariant derivative of a function vanishes off its topological support. -/
theorem groupDirectionalValue_eq_zero_of_notMem_tsupport (X : GroupLieAlgebra J M)
    {f : M → ℂ} {g : M} (hg : g ∉ tsupport f) : groupDirectionalValue J X f g = 0 := by
  have hf : ∀ᶠ y in 𝓝 g, f y = 0 := notMem_tsupport_iff_eventuallyEq.mp hg
  have ht : Tendsto (fun h : M => g * h) (𝓝 1) (𝓝 g) := by
    have hc : Continuous (fun h : M => g * h) := continuous_const.mul continuous_id
    simpa only [mul_one] using hc.tendsto 1
  have he : (fun h : M => f (g * h)) =ᶠ[𝓝 1] fun _ => (0 : ℂ) := ht.eventually hf
  unfold groupDirectionalValue mvfderiv
  rw [he.mfderiv_eq, mfderiv_const]
  simp

omit [LieGroup J ∞ M] in
/-- The topological support of an invariant derivative lies in that of the function. -/
theorem tsupport_groupDirectionalValue_subset (X : GroupLieAlgebra J M) (f : M → ℂ) :
    tsupport (groupDirectionalValue J X f) ⊆ tsupport f := by
  refine closure_minimal (fun g hg => ?_) (isClosed_tsupport f)
  by_contra hgf
  exact hg (groupDirectionalValue_eq_zero_of_notMem_tsupport J X hgf)

end General

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private local instance : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ R.lieAlgebra)

open Classical in
/-- **The value of an operator of `C_c^∞(G)` at a function**: `T f` when `f` is a test function,
and `0` otherwise. -/
def testApply (T : Module.End ℂ R.smoothTestFunctions) (f : G → ℂ) : G → ℂ :=
  if hf : f ∈ R.smoothTestFunctions then (T ⟨f, hf⟩ : G → ℂ) else 0

theorem testApply_of_mem (T : Module.End ℂ R.smoothTestFunctions) {f : G → ℂ}
    (hf : f ∈ R.smoothTestFunctions) : R.testApply T f = (T ⟨f, hf⟩ : G → ℂ) := by
  unfold testApply
  exact dite_eq_left_of_eq_true (eq_true hf)

theorem testApply_mem (T : Module.End ℂ R.smoothTestFunctions) {f : G → ℂ}
    (hf : f ∈ R.smoothTestFunctions) : R.testApply T f ∈ R.smoothTestFunctions := by
  rw [R.testApply_of_mem T hf]
  exact (T ⟨f, hf⟩).2

theorem distributionPairing_eq_testApply (T : Module.End ℂ R.smoothTestFunctions) (f : G → ℂ) :
    R.distributionPairing T f = R.testApply T f 1 := by
  unfold distributionPairing testApply
  split_ifs <;> rfl

/-- **Smooth compactly supported functions on `G × G`**, for the product of the exponential
charts. -/
def IsProductTest (Φ : G × G → ℂ) : Prop :=
  ContMDiff ((I).prod I) 𝓘(ℝ, ℂ) ∞ Φ ∧ HasCompactSupport Φ

variable {R}

namespace IsProductTest

theorem continuous {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) : Continuous Φ :=
  hΦ.1.continuous

theorem hasCompactSupport_snd {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) (x : G) :
    HasCompactSupport (fun y => Φ (x, y)) := by
  have : T2Space G := R.isEmbedding.t2Space
  refine HasCompactSupport.intro (hΦ.2.isCompact.image continuous_snd) (fun y hy => ?_)
  refine image_eq_zero_of_notMem_tsupport (fun hxy => hy ⟨(x, y), hxy, rfl⟩)

theorem hasCompactSupport_fst {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) (y : G) :
    HasCompactSupport (fun x => Φ (x, y)) := by
  have : T2Space G := R.isEmbedding.t2Space
  refine HasCompactSupport.intro (hΦ.2.isCompact.image continuous_fst) (fun x hx => ?_)
  refine image_eq_zero_of_notMem_tsupport (fun hxy => hx ⟨(x, y), hxy, rfl⟩)

theorem slice_mem {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) (x : G) :
    (fun y => Φ (x, y)) ∈ R.smoothTestFunctions :=
  ⟨hΦ.1.comp (contMDiff_const.prodMk contMDiff_id), hΦ.hasCompactSupport_snd x⟩

/-- An invariant derivative in the second variable of a product test function is a product test
function. -/
theorem directional {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) (X : GroupLieAlgebra I G) :
    R.IsProductTest (groupDirectionalValue ((I).prod I) ((0 : GroupLieAlgebra I G), X) Φ) := by
  refine ⟨contMDiff_groupDirectionalValue ((I).prod I) _ hΦ.1, ?_⟩
  exact hΦ.2.mono' ((subset_tsupport _).trans (tsupport_groupDirectionalValue_subset ((I).prod I) _ Φ))

theorem add {Φ Ψ : G × G → ℂ} (hΦ : R.IsProductTest Φ) (hΨ : R.IsProductTest Ψ) :
    R.IsProductTest (Φ + Ψ) :=
  ⟨hΦ.1.add hΨ.1, hΦ.2.add hΨ.2⟩

theorem smul {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) (c : ℂ) : R.IsProductTest (c • Φ) :=
  ⟨(contDiff_const_smul c).contMDiff.comp hΦ.1, hΦ.2.smul_left⟩

/-- Composition with a smooth homeomorphism in the second variable preserves product test
functions. -/
theorem comp_snd {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) (e : G ≃ₜ G)
    (he : ContMDiff I I ∞ e) : R.IsProductTest (fun p : G × G => Φ (p.1, e p.2)) :=
  ⟨hΦ.1.comp (contMDiff_fst.prodMk (he.comp contMDiff_snd)),
    hΦ.2.comp_homeomorph ((Homeomorph.refl G).prodCongr e)⟩

theorem exists_bound {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) : ∃ C, ∀ p, ‖Φ p‖ ≤ C :=
  hΦ.continuous.bounded_above_of_compact_support hΦ.2

section Measure

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]

theorem integrable_fst {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) (y : G) :
    Integrable (fun x => Φ (x, y)) μ :=
  (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (hΦ.hasCompactSupport_fst y)

/-- A product test function is dominated, uniformly in the second variable, by an integrable
function of the first. -/
theorem exists_dominating {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) :
    ∃ bound : G → ℝ, Integrable bound μ ∧ ∀ x y, ‖Φ (x, y)‖ ≤ bound x := by
  have : T2Space G := R.isEmbedding.t2Space
  obtain ⟨C, hC⟩ := hΦ.exists_bound
  have hS : IsCompact (Prod.fst '' tsupport Φ) := hΦ.2.isCompact.image continuous_fst
  refine ⟨(Prod.fst '' tsupport Φ).indicator (fun _ => C), ?_, fun x y => ?_⟩
  · exact (integrable_indicator_iff hS.measurableSet).2
      (integrableOn_const hS.measure_lt_top.ne)
  · by_cases hx : x ∈ Prod.fst '' tsupport Φ
    · rw [indicator_of_mem hx]
      exact hC _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport
        (fun hxy => hx ⟨(x, y), hxy, rfl⟩), norm_zero]

variable (μ) in
/-- Differentiation under the integral sign for product test functions: the integrals in the
first variable are smooth, and their invariant derivatives are the integrals of the invariant
derivatives in the second variable. -/
theorem contMDiff_integral_and_directional :
    (∀ Φ : {Φ : G × G → ℂ // R.IsProductTest Φ},
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => ∫ x, Φ.1 (x, y) ∂μ)) ∧
    ∀ (Φ : {Φ : G × G → ℂ // R.IsProductTest Φ}) (X : GroupLieAlgebra I G),
      groupDirectionalValue I X (fun y => ∫ x, Φ.1 (x, y) ∂μ) =
        fun y => ∫ x, groupDirectionalValue ((I).prod I) ((0 : GroupLieAlgebra I G), X) Φ.1
          (x, y) ∂μ :=
by
  let A := {Φ : G × G → ℂ // R.IsProductTest Φ}
  let f : A → G → G → ℂ := fun Φ x y => Φ.1 (x, y)
  let step : GroupLieAlgebra I G → A → A := fun X Φ => ⟨_, Φ.2.directional X⟩
  have hs : ∀ Φ x, ContMDiff I 𝓘(ℝ, ℂ) ∞ (f Φ x) := fun Φ x => (Φ.2.slice_mem x).1
  have hder : ∀ Φ x X, groupDirectionalValue I X (f Φ x) = f (step X Φ) x :=
    fun Φ x X => funext fun y => (groupDirectionalValue_prod_snd X Φ.2.1 x y).symm
  have hmeas : ∀ Φ y, AEStronglyMeasurable (fun x => f Φ x y) μ :=
    fun Φ y => (Φ.2.integrable_fst y).aestronglyMeasurable
  have hdom : ∀ Φ (y₀ : G), ∃ U ∈ 𝓝 y₀, ∃ bound : G → ℝ, Integrable bound μ ∧
      ∀ x, ∀ y ∈ U, ‖f Φ x y‖ ≤ bound x := fun Φ _ => by
    obtain ⟨b, hb, hle⟩ := Φ.2.exists_dominating (μ := μ)
    exact ⟨univ, univ_mem, b, hb, fun x y _ => hle x y⟩
  exact contMDiff_integral_of_dominated_invariantDerivatives step hs hder hmeas hdom

omit [BorelSpace G] [IsFiniteMeasureOnCompacts μ] in
theorem hasCompactSupport_integral {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) :
    HasCompactSupport (fun y => ∫ x, Φ (x, y) ∂μ) := by
  have : T2Space G := R.isEmbedding.t2Space
  refine HasCompactSupport.intro (hΦ.2.isCompact.image continuous_snd) (fun y hy => ?_)
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  exact image_eq_zero_of_notMem_tsupport (fun hxy => hy ⟨(x, y), hxy, rfl⟩)

/-- The integral in the first variable of a product test function is a test function. -/
theorem integral_mem {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) :
    (fun y => ∫ x, Φ (x, y) ∂μ) ∈ R.smoothTestFunctions :=
  ⟨(contMDiff_integral_and_directional μ).1 ⟨Φ, hΦ⟩, hΦ.hasCompactSupport_integral⟩

end Measure

end IsProductTest

section TestApply

theorem testApply_add (S T : Module.End ℂ R.smoothTestFunctions) {f : G → ℂ}
    (hf : f ∈ R.smoothTestFunctions) :
    R.testApply (S + T) f = R.testApply S f + R.testApply T f := by
  rw [R.testApply_of_mem _ hf, R.testApply_of_mem _ hf, R.testApply_of_mem _ hf]
  rfl

theorem testApply_smul (c : ℂ) (T : Module.End ℂ R.smoothTestFunctions) {f : G → ℂ}
    (hf : f ∈ R.smoothTestFunctions) : R.testApply (c • T) f = c • R.testApply T f := by
  rw [R.testApply_of_mem _ hf, R.testApply_of_mem _ hf]
  rfl

theorem testApply_zero {f : G → ℂ} (hf : f ∈ R.smoothTestFunctions) : R.testApply 0 f = 0 := by
  rw [R.testApply_of_mem _ hf]
  rfl

theorem testApply_one {f : G → ℂ} (hf : f ∈ R.smoothTestFunctions) : R.testApply 1 f = f := by
  rw [R.testApply_of_mem _ hf]
  rfl

theorem testApply_mul (S T : Module.End ℂ R.smoothTestFunctions) {f : G → ℂ}
    (hf : f ∈ R.smoothTestFunctions) :
    R.testApply (S * T) f = R.testApply S (R.testApply T f) := by
  rw [R.testApply_of_mem T hf, R.testApply_of_mem S (T ⟨f, hf⟩).2, R.testApply_of_mem _ hf]
  rfl

theorem testApply_sub (T : Module.End ℂ R.smoothTestFunctions) {f g : G → ℂ}
    (hf : f ∈ R.smoothTestFunctions) (hg : g ∈ R.smoothTestFunctions) :
    R.testApply T (f - g) = R.testApply T f - R.testApply T g := by
  rw [R.testApply_of_mem T hf, R.testApply_of_mem T hg,
    R.testApply_of_mem T (R.smoothTestFunctions.sub_mem hf hg)]
  exact congrArg Subtype.val (T.map_sub ⟨f, hf⟩ ⟨g, hg⟩)

theorem testApply_transport (σ : R.SmoothKAutomorphism) (T : Module.End ℂ R.smoothTestFunctions)
    {f : G → ℂ} (hf : f ∈ R.smoothTestFunctions) (y : G) :
    R.testApply (σ.transport T) f y =
      R.testApply T (f ∘ σ.toMulEquiv) (σ.toMulEquiv.symm y) := by
  have hf' : f ∘ σ.toMulEquiv ∈ R.smoothTestFunctions :=
    R.comp_mem_smoothTestFunctions hf σ.toHomeomorph σ.contMDiff_toFun
  rw [R.testApply_of_mem _ hf, R.testApply_of_mem _ hf']
  rfl

theorem envelopingTestAction_ι (Z : R.complexLieAlgebra) :
    R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ Z) =
      Langlands.Archimedean.rightRegularTestEnvelopingAction (E := R.lieAlgebra) (G := G)
        (UniversalEnvelopingAlgebra.ι ℂ (R.complexChartLieHom Z)) := by
  exact congrArg (Langlands.Archimedean.rightRegularTestEnvelopingAction (E := R.lieAlgebra)
    (G := G)) (UniversalEnvelopingAlgebra.lift_ι_apply ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp R.complexChartLieHom) Z)

theorem testApply_envelopingTestAction_ι_tmul (c : ℂ) (X : R.lieAlgebra) {f : G → ℂ}
    (hf : f ∈ R.smoothTestFunctions) (y : G) :
    R.testApply (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X))) f y =
      c • groupDirectionalValue I (R.expChartLieEquiv X) f y := by
  rw [R.testApply_of_mem _ hf, R.envelopingTestAction_ι]
  exact Langlands.Archimedean.rightRegularTestEnvelopingAction_ι_tmul c (R.expChartLieEquiv X)
    ⟨f, hf⟩ y

section Density

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

theorem testApply_densityOperator {h : G → ℂ}
    (hh : Continuous (fun k : R.maximalCompact => h k)) {f : G → ℂ}
    (hf : f ∈ R.smoothTestFunctions) (x : G) :
    R.testApply (R.densityOperator h) f x =
      ∫ k, h k * f (x * k) ∂R.maximalCompactHaar := by
  rw [R.testApply_of_mem _ hf]
  exact R.densityOperator_apply hh _ x

end Density

end TestApply

private theorem subset_mul_maximalCompact (s : Set G) : s ⊆ s * (R.maximalCompact : Set G) :=
  fun g hg => ⟨g, hg, 1, R.maximalCompact.one_mem, mul_one g⟩

section Exchange

variable [MeasurableSpace G]

variable (μ) in
/-- **Integral exchange for an operator `T` of `C_c^∞(G)`** with respect to a measure `μ` on `G`:
`T` enlarges topological supports at most by right multiplication by `K`, it acts on the second
variable of the smooth compactly supported functions on `G × G` without leaving that class, and
it commutes with integration in the first variable against `μ`. -/
structure IsIntegralExchange (μ : Measure G) (T : Module.End ℂ R.smoothTestFunctions) : Prop where
  tsupport_subset (f : R.smoothTestFunctions) :
    tsupport (T f : G → ℂ) ⊆ tsupport (f : G → ℂ) * (R.maximalCompact : Set G)
  isProductTest {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) :
    R.IsProductTest (fun p : G × G => R.testApply T (fun y => Φ (p.1, y)) p.2)
  integral_eq {Φ : G × G → ℂ} (hΦ : R.IsProductTest Φ) (y : G) :
    ∫ x, R.testApply T (fun y => Φ (x, y)) y ∂μ = R.testApply T (fun y => ∫ x, Φ (x, y) ∂μ) y

variable [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]

namespace IsIntegralExchange

theorem one : IsIntegralExchange μ (1 : Module.End ℂ R.smoothTestFunctions) where
  tsupport_subset f := subset_mul_maximalCompact _
  isProductTest {Φ} hΦ := by
    convert hΦ using 1
    funext p
    rw [R.testApply_one (hΦ.slice_mem p.1)]
  integral_eq {Φ} hΦ y := by
    have h : ∀ x, R.testApply 1 (fun y => Φ (x, y)) y = Φ (x, y) := fun x => by
      rw [R.testApply_one (hΦ.slice_mem x)]
    rw [integral_congr_ae (Eventually.of_forall h), R.testApply_one hΦ.integral_mem]

theorem zero : IsIntegralExchange μ (0 : Module.End ℂ R.smoothTestFunctions) where
  tsupport_subset f := by
    have h : ((0 : Module.End ℂ R.smoothTestFunctions) f : G → ℂ) = 0 := rfl
    rw [h, tsupport_zero]
    exact empty_subset _
  isProductTest {Φ} hΦ := by
    have h : (fun p : G × G => R.testApply 0 (fun y => Φ (p.1, y)) p.2) = 0 :=
      funext fun p => by
        rw [R.testApply_zero (hΦ.slice_mem p.1)]
        rfl
    rw [h]
    exact ⟨contMDiff_const, HasCompactSupport.zero⟩
  integral_eq {Φ} hΦ y := by
    have h : ∀ x, R.testApply 0 (fun y => Φ (x, y)) y = 0 := fun x => by
      rw [R.testApply_zero (hΦ.slice_mem x)]
      rfl
    rw [integral_congr_ae (Eventually.of_forall h), R.testApply_zero hΦ.integral_mem, integral_zero]
    rfl

theorem add {S T : Module.End ℂ R.smoothTestFunctions} (hS : IsIntegralExchange μ S)
    (hT : IsIntegralExchange μ T) : IsIntegralExchange μ (S + T) where
  tsupport_subset f := by
    have h : ((S + T) f : G → ℂ) = (S f : G → ℂ) + (T f : G → ℂ) := rfl
    rw [h]
    exact (tsupport_add _ _).trans (union_subset (hS.tsupport_subset f) (hT.tsupport_subset f))
  isProductTest {Φ} hΦ := by
    convert (hS.isProductTest hΦ).add (hT.isProductTest hΦ) using 1
    funext p
    rw [R.testApply_add S T (hΦ.slice_mem p.1)]
    rfl
  integral_eq {Φ} hΦ y := by
    have h : ∀ x, R.testApply (S + T) (fun y => Φ (x, y)) y =
        R.testApply S (fun y => Φ (x, y)) y + R.testApply T (fun y => Φ (x, y)) y := fun x => by
      rw [R.testApply_add S T (hΦ.slice_mem x)]
      rfl
    rw [integral_congr_ae (Eventually.of_forall h),
      integral_add ((hS.isProductTest hΦ).integrable_fst y) ((hT.isProductTest hΦ).integrable_fst y),
      hS.integral_eq hΦ, hT.integral_eq hΦ, R.testApply_add S T hΦ.integral_mem]
    rfl

theorem smul {T : Module.End ℂ R.smoothTestFunctions} (hT : IsIntegralExchange μ T) (c : ℂ) :
    IsIntegralExchange μ (c • T) where
  tsupport_subset f := by
    have h : ((c • T) f : G → ℂ) = c • (T f : G → ℂ) := rfl
    rw [h]
    exact (closure_mono (Function.support_const_smul_subset c _)).trans (hT.tsupport_subset f)
  isProductTest {Φ} hΦ := by
    convert (hT.isProductTest hΦ).smul c using 1
    funext p
    rw [R.testApply_smul c T (hΦ.slice_mem p.1)]
    rfl
  integral_eq {Φ} hΦ y := by
    have h : ∀ x, R.testApply (c • T) (fun y => Φ (x, y)) y =
        c • R.testApply T (fun y => Φ (x, y)) y := fun x => by
      rw [R.testApply_smul c T (hΦ.slice_mem x)]
      rfl
    rw [integral_congr_ae (Eventually.of_forall h), integral_smul, hT.integral_eq hΦ,
      R.testApply_smul c T hΦ.integral_mem]
    rfl

theorem mul {S T : Module.End ℂ R.smoothTestFunctions} (hS : IsIntegralExchange μ S)
    (hT : IsIntegralExchange μ T) : IsIntegralExchange μ (S * T) where
  tsupport_subset f := by
    intro g hg
    obtain ⟨a, ha, k, hk, rfl⟩ := hS.tsupport_subset (T f) hg
    obtain ⟨b, hb, k', hk', rfl⟩ := hT.tsupport_subset f ha
    exact ⟨b, hb, k' * k, R.maximalCompact.mul_mem hk' hk, (mul_assoc _ _ _).symm⟩
  isProductTest {Φ} hΦ := by
    convert hS.isProductTest (hT.isProductTest hΦ) using 1
    funext p
    rw [R.testApply_mul S T (hΦ.slice_mem p.1)]
  integral_eq {Φ} hΦ y := by
    have h : ∀ x, R.testApply (S * T) (fun y => Φ (x, y)) y =
        R.testApply S (fun y' => R.testApply T (fun y => Φ (x, y)) y') y := fun x => by
      rw [R.testApply_mul S T (hΦ.slice_mem x)]
    refine (integral_congr_ae (Eventually.of_forall h)).trans
      ((hS.integral_eq (hT.isProductTest hΦ) y).trans ?_)
    rw [R.testApply_mul S T hΦ.integral_mem]
    congr 1
    funext y'
    exact hT.integral_eq hΦ y'

theorem transport (σ : R.SmoothKAutomorphism) {T : Module.End ℂ R.smoothTestFunctions}
    (hT : IsIntegralExchange μ T) : IsIntegralExchange μ (σ.transport T) where
  tsupport_subset f := by
    intro g hg
    have hf' : (f : G → ℂ) ∘ σ.toMulEquiv ∈ R.smoothTestFunctions :=
      R.comp_mem_smoothTestFunctions f.2 σ.toHomeomorph σ.contMDiff_toFun
    have h : (σ.transport T f : G → ℂ) = (T ⟨_, hf'⟩ : G → ℂ) ∘ σ.toMulEquiv.symm := rfl
    rw [h] at hg
    have hg' := tsupport_comp_subset_preimage _ σ.toHomeomorph.symm.continuous hg
    obtain ⟨a, ha, k, hk, he⟩ := hT.tsupport_subset ⟨_, hf'⟩ hg'
    have ha' := tsupport_comp_subset_preimage _ σ.toHomeomorph.continuous ha
    refine ⟨σ.toMulEquiv a, ha', σ.toMulEquiv k, ?_, ?_⟩
    · rw [← σ.map_maximalCompact]
      exact ⟨k, hk, rfl⟩
    · have he' : a * k = σ.toMulEquiv.symm g := he
      change σ.toMulEquiv a * σ.toMulEquiv k = g
      rw [← map_mul, he']
      exact σ.toMulEquiv.apply_symm_apply g
  isProductTest {Φ} hΦ := by
    convert (hT.isProductTest (hΦ.comp_snd σ.toHomeomorph σ.contMDiff_toFun)).comp_snd
      σ.toHomeomorph.symm σ.contMDiff_invFun using 1
    funext p
    rw [R.testApply_transport σ T (hΦ.slice_mem p.1)]
    rfl
  integral_eq {Φ} hΦ y := by
    have hΦ' := hΦ.comp_snd σ.toHomeomorph σ.contMDiff_toFun
    have h : ∀ x, R.testApply (σ.transport T) (fun y => Φ (x, y)) y =
        R.testApply T (fun y => Φ (x, σ.toMulEquiv y)) (σ.toMulEquiv.symm y) := fun x =>
      R.testApply_transport σ T (hΦ.slice_mem x) y
    refine (integral_congr_ae (Eventually.of_forall h)).trans ((hT.integral_eq hΦ' _).trans ?_)
    exact (R.testApply_transport σ T hΦ.integral_mem y).symm

theorem envelopingTestAction_ι_tmul (c : ℂ) (X : R.lieAlgebra) :
    IsIntegralExchange μ (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X))) where
  tsupport_subset f := by
    have h : (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) f : G → ℂ) =
        c • groupDirectionalValue I (R.expChartLieEquiv X) f := by
      funext y
      rw [← R.testApply_of_mem _ f.2]
      exact R.testApply_envelopingTestAction_ι_tmul c X f.2 y
    rw [h]
    exact (closure_mono (Function.support_const_smul_subset c _)).trans
      ((tsupport_groupDirectionalValue_subset I _ _).trans (subset_mul_maximalCompact _))
  isProductTest {Φ} hΦ := by
    convert (hΦ.directional (R.expChartLieEquiv X)).smul c using 1
    funext p
    rw [R.testApply_envelopingTestAction_ι_tmul c X (hΦ.slice_mem p.1),
      ← groupDirectionalValue_prod_snd _ hΦ.1]
    rfl
  integral_eq {Φ} hΦ y := by
    have h : ∀ x, R.testApply (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ
        (c ⊗ₜ[ℝ] X))) (fun y => Φ (x, y)) y = c • groupDirectionalValue ((I).prod I)
          ((0 : GroupLieAlgebra I G), R.expChartLieEquiv X) Φ (x, y) := fun x => by
      rw [R.testApply_envelopingTestAction_ι_tmul c X (hΦ.slice_mem x)]
      exact congrArg (c • ·) (groupDirectionalValue_prod_snd (R.expChartLieEquiv X) hΦ.1 x y).symm
    rw [integral_congr_ae (Eventually.of_forall h), integral_smul,
      R.testApply_envelopingTestAction_ι_tmul c X hΦ.integral_mem]
    exact congrArg (c • ·)
      (congrFun ((IsProductTest.contMDiff_integral_and_directional μ).2 ⟨Φ, hΦ⟩ _) y).symm

theorem envelopingTestAction (u : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :
    IsIntegralExchange μ (R.envelopingTestAction u) := by
  have hu : u ∈ Algebra.adjoin ℂ
      (range (UniversalEnvelopingAlgebra.ι ℂ : R.complexLieAlgebra → _)) := by
    rw [Langlands.Algebra.LieCasimir.enveloping_adjoin_range]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨Z, rfl⟩ := hu
    induction Z using TensorProduct.inductionOn with
    | tmul c X => exact envelopingTestAction_ι_tmul c X
    | add Z W hZ hW => rw [map_add, map_add]; exact hZ.add hW
  | algebraMap c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact one.smul c
  | add u v _ _ hu hv => rw [map_add]; exact hu.add hv
  | mul u v _ _ hu hv => rw [map_mul]; exact hu.mul hv

section Density

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

theorem densityOperator {h : G → ℂ} (hh : Continuous (fun k : R.maximalCompact => h k)) :
    IsIntegralExchange μ (R.densityOperator h) where
  tsupport_subset f := by
    have : T2Space G := R.isEmbedding.t2Space
    refine closure_minimal (fun x hx => ?_)
      ((isClosed_tsupport _).mul_right_of_isCompact R.isMaximalCompact.1)
    by_contra hxK
    apply hx
    rw [← R.testApply_of_mem _ f.2, R.testApply_densityOperator hh f.2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun k => ?_)
    have hk : (f : G → ℂ) (x * k) = 0 := image_eq_zero_of_notMem_tsupport fun hk =>
      hxK ⟨x * k, hk, (k : G)⁻¹, R.maximalCompact.inv_mem k.2, by group⟩
    simp [hk]
  isProductTest {Φ} hΦ := by
    have : T2Space G := R.isEmbedding.t2Space
    have : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isMaximalCompact.1
    have hfun : (fun p : G × G => R.testApply (R.densityOperator h) (fun y => Φ (p.1, y)) p.2) =
        fun p => ∫ k, h k * Φ (p.1, p.2 * k) ∂R.maximalCompactHaar :=
      funext fun p => R.testApply_densityOperator hh (hΦ.slice_mem p.1) p.2
    rw [hfun]
    refine ⟨?_, ?_⟩
    · have hs : ContMDiff (((I).prod I).prod I) 𝓘(ℝ, ℂ) ∞
          (fun q : (G × G) × G => Φ (q.1.1, q.1.2 * q.2)) :=
        hΦ.1.comp (contMDiff_fst.fst.prodMk (contMDiff_fst.snd.mul contMDiff_snd))
      have hi := contMDiff_boundarylessWeightedIntegral I R.maximalCompactHaar ⟨fun k => h k, hh⟩
        ⟨Subtype.val, continuous_subtype_val⟩ ((I).prod I) _ hs
      simpa only [ContinuousMap.coe_mk, smul_eq_mul, mul_comm] using hi
    · refine HasCompactSupport.intro ((hΦ.2.isCompact.prod isCompact_univ).image
        (f := fun q : (G × G) × R.maximalCompact => (q.1.1, q.1.2 * (q.2 : G)⁻¹))
        (by fun_prop)) (fun p hp => ?_)
      refine integral_eq_zero_of_ae (Eventually.of_forall fun k => ?_)
      have hk : Φ (p.1, p.2 * k) = 0 := image_eq_zero_of_notMem_tsupport fun hk =>
        hp ⟨((p.1, p.2 * k), k), ⟨hk, mem_univ _⟩, by simp⟩
      simp [hk]
  integral_eq {Φ} hΦ y := by
    have : T2Space G := R.isEmbedding.t2Space
    have : SecondCountableTopology G := R.secondCountableTopology
    have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
    have : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isMaximalCompact.1
    have h1 : ∀ x, R.testApply (R.densityOperator h) (fun y => Φ (x, y)) y =
        ∫ k, h k * Φ (x, y * k) ∂R.maximalCompactHaar := fun x =>
      R.testApply_densityOperator hh (hΦ.slice_mem x) y
    rw [integral_congr_ae (Eventually.of_forall h1), R.testApply_densityOperator hh hΦ.integral_mem]
    have hint : Integrable (Function.uncurry fun x (k : R.maximalCompact) => h k * Φ (x, y * k))
        (μ.prod R.maximalCompactHaar) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (hh.comp continuous_snd).mul (hΦ.continuous.comp (continuous_fst.prodMk
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      · refine HasCompactSupport.intro ((hΦ.2.isCompact.image continuous_fst).prod isCompact_univ)
          (fun q hq => ?_)
        have hq' : Φ (q.1, y * q.2) = 0 := image_eq_zero_of_notMem_tsupport fun hk =>
          hq ⟨⟨_, hk, rfl⟩, mem_univ _⟩
        simp [Function.uncurry, hq']
    rw [integral_integral_swap hint]
    exact integral_congr_ae (Eventually.of_forall fun k => integral_const_mul _ _)

end Density

/-- **Every element of `R(𝔤, K)` exchanges with integrals** against a measure on `G` that is finite
on compact sets. -/
theorem of_mem_kFiniteDistributionAlgebra {T : Module.End ℂ R.smoothTestFunctions}
    (hT : T ∈ R.kFiniteDistributionAlgebra) : IsIntegralExchange μ T := by
  induction hT using NonUnitalAlgebra.adjoin_induction with
  | mem T hT =>
    obtain ⟨σ, u, h, hh, rfl⟩ := hT
    exact ((envelopingTestAction u).mul (densityOperator hh.1)).transport σ
  | zero => exact zero
  | add S T _ _ hS hT => exact hS.add hT
  | mul S T _ _ hS hT => exact hS.mul hT
  | smul c T _ hT => exact hT.smul c

end IsIntegralExchange

end Exchange

end Langlands.RealReductive.RealReductiveGroup
