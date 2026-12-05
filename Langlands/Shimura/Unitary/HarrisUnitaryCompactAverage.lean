import Langlands.Shimura.Unitary.HarrisUnitaryQuotientSmoothing
import Langlands.Shimura.Unitary.HarrisArithmeticQuotient
import Langlands.Representation.CompactRepresentativeWeights
import Langlands.Representation.Archimedean.CompactSmoothApproximation

/-! # Averaging smooth functions on the norm-one quotient over the compact subgroup -/

noncomputable section

open MeasureTheory Function Set
open scoped ContDiff Manifold Matrix.Norms.Operator NNReal ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "hU" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
local notation "IU" => 𝓘(ℝ, 𝔤₀)

local instance harrisUnitaryCompactAverageLocallyCompactSpace :
    LocallyCompactSpace (HarrisUnitaryGroup n I d) := (hU).locallyCompactSpace
local instance harrisUnitaryCompactAverageSecondCountableTopology :
    SecondCountableTopology (HarrisUnitaryGroup n I d) :=
  secondCountableTopology_subgroup _
local instance harrisUnitaryCompactAverageGroupMeasurableSpace :
    MeasurableSpace (HarrisUnitaryGroup n I d) := borel _
local instance harrisUnitaryCompactAverageGroupBorelSpace :
    BorelSpace (HarrisUnitaryGroup n I d) := ⟨rfl⟩
local instance harrisUnitaryCompactAverageCompactSpace :
    CompactSpace (harrisUnitaryCompact n I d) := compactSpace_harrisUnitaryCompact n I d
local instance harrisUnitaryCompactAverageCompactSecondCountableTopology :
    SecondCountableTopology (harrisUnitaryCompact n I d) :=
  TopologicalSpace.Subtype.secondCountableTopology _
local instance harrisUnitaryCompactAverageCompactMeasurableSpace :
    MeasurableSpace (harrisUnitaryCompact n I d) := borel _
local instance harrisUnitaryCompactAverageCompactBorelSpace :
    BorelSpace (harrisUnitaryCompact n I d) := ⟨rfl⟩

/-! ### A faithful matrix representation of the compact subgroup -/

/-- Coordinates of the ambient matrix algebra. -/
def harrisUnitaryMatrixCoordinates : M ≃ₗ[ℂ] (I × Fin n × Fin n → ℂ) where
  toFun m p := m p.1 p.2.1 p.2.2
  invFun v i a b := v (i, a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The compact subgroup acts on the ambient matrix algebra by left multiplication, written in
coordinates. -/
def harrisUnitaryCompactMatrixRep : Representation ℂ Kc (I × Fin n × Fin n → ℂ) where
  toFun k := (harrisUnitaryMatrixCoordinates (n := n) (I := I)).toLinearMap ∘ₗ
    LinearMap.mulLeft ℂ (((k : G¹) : Mˣ) : M) ∘ₗ
    (harrisUnitaryMatrixCoordinates (n := n) (I := I)).symm.toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro v
    simp
  map_mul' k k' := by
    apply LinearMap.ext
    intro v
    simp

omit [Fintype I] in
theorem harrisUnitaryCompactMatrixRep_apply (k : Kc) (v : I × Fin n × Fin n → ℂ) :
    harrisUnitaryCompactMatrixRep k v = harrisUnitaryMatrixCoordinates
      ((((k : G¹) : Mˣ) : M) * harrisUnitaryMatrixCoordinates.symm v) :=
  rfl

theorem continuous_harrisUnitaryCompactMatrixRep (v : I × Fin n × Fin n → ℂ) :
    Continuous fun k : Kc => harrisUnitaryCompactMatrixRep k v := by
  have he : Continuous (harrisUnitaryMatrixCoordinates (n := n) (I := I)) :=
    (harrisUnitaryMatrixCoordinates (n := n) (I := I)).toLinearMap.continuous_of_finiteDimensional
  have hk : Continuous fun k : Kc => (((k : G¹) : Mˣ) : M) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact he.comp (hk.mul continuous_const)

omit [Fintype I] in
theorem harrisUnitaryCompactMatrixRep_injective :
    Function.Injective (harrisUnitaryCompactMatrixRep (n := n) (I := I) (d := d)) := by
  intro k k' h
  have h1 := LinearMap.congr_fun h (harrisUnitaryMatrixCoordinates 1)
  simp only [harrisUnitaryCompactMatrixRep_apply, LinearEquiv.symm_apply_apply, mul_one] at h1
  exact Subtype.ext (Subtype.ext (Units.ext (harrisUnitaryMatrixCoordinates.injective h1)))

/-- Weights on the compact subgroup with finite-dimensional left-translation span are uniformly
dense (Stone–Weierstrass through the faithful matrix representation). -/
theorem dense_harrisUnitaryCompact_finiteWeights :
    Dense (Langlands.CompactRepresentativeWeights.finiteWeights (K := Kc) : Set C(Kc, ℂ)) :=
  Langlands.CompactRepresentativeWeights.dense_finiteWeights harrisUnitaryCompactMatrixRep
    continuous_harrisUnitaryCompactMatrixRep harrisUnitaryCompactMatrixRep_injective

/-! ### Compact averages of functions on the quotient -/

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "q" => leftQuotientMap Δ
local notation "R∞" => harrisUnitarySmoothCompactAction n I d Δ

local instance harrisUnitaryCompactAverageQuotientMeasurableSpace :
    MeasurableSpace (LeftQuotient Δ) := borel _
local instance harrisUnitaryCompactAverageQuotientBorelSpace :
    BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
local instance harrisUnitaryCompactAverageSmoothAddCommGroup :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) := Submodule.addCommGroup _

/-- The average `z ↦ ∫_K a(k) F(z k) dν(k)` of a function on the quotient over right translation
by the compact subgroup, against a weight `a`. -/
def harrisUnitaryCompactAverage (ν : Measure Kc) (a : Kc → ℂ) (F : Q → ℂ) : Q → ℂ :=
  fun z => ∫ k, a k * F (rightTranslate Δ (k : G¹) z) ∂ν

omit [Fintype I] in
theorem harrisUnitaryCompactAverage_mk (ν : Measure Kc) (a : Kc → ℂ) (F : Q → ℂ) (x : G¹) :
    harrisUnitaryCompactAverage Δ ν a F (q x) = ∫ k, a k * F (q (x * k)) ∂ν :=
  rfl

/-- **Smoothness of compact averages**: the compact average of a smooth function against a
continuous weight is smooth. Near `exp(Y) x` it is `Y ↦ ∫ a(k) F(Δ exp(Y) x k) dν(k)`, which is
smooth by differentiation under the integral sign (`compactManifoldIntegrableWeight`). -/
theorem harrisUnitaryCompactAverage_mem (ν : Measure Kc) [IsFiniteMeasure ν] (a : C(Kc, ℂ))
    (F : S∞) : harrisUnitaryCompactAverage Δ ν a F.val ∈ S∞ := by
  let h := hU
  let _ := h.chartedSpace
  have := h.lieGroup ∞
  have hF : ContMDiff IU 𝓘(ℝ, ℂ) ∞ (fun g : G¹ => F.val (q g)) :=
    (mem_harrisUnitarySmoothQuotient_iff Δ _).1 F.2
  intro x
  let j : C(Kc, G¹) := ⟨Subtype.val, continuous_subtype_val⟩
  let kern : 𝔤₀ × G¹ → ℂ := fun p => F.val (q (h.expG p.1 * x * p.2))
  have hkern : ContMDiff (ModelWithCorners.prod IU IU) 𝓘(ℝ, ℂ) ∞ kern :=
    hF.comp (((h.contMDiff_expG.comp contMDiff_fst).mul contMDiff_const).mul contMDiff_snd)
  have hai : Integrable (a : Kc → ℂ) ν :=
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨-, hsmooth, -⟩ := Langlands.Analysis.compactManifoldIntegrableWeight Kc 𝔤₀ 𝔤₀ 𝔤₀ G¹ ℂ
    ν a a.continuous.measurable hai j kern hkern
  have hcd := contMDiff_iff_contDiff.1 hsmooth
  refine hcd.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
  change ∫ k, a k * F.val (q (harrisUnitaryExp n I d Y * x * k)) ∂ν =
    ∫ k, a k • F.val (q (h.expG Y * x * k)) ∂ν
  rfl

/-- A smooth function on the quotient is continuous along each compact orbit. -/
theorem continuous_harrisUnitarySmooth_compactOrbit (F : S∞) (z : Q) :
    Continuous fun k : Kc => F.val (rightTranslate Δ (k : G¹) z) := by
  let _ := (hU).chartedSpace
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  have hF : Continuous (fun g : G¹ => F.val (q g)) :=
    ((mem_harrisUnitarySmoothQuotient_iff Δ _).1 F.2).continuous
  exact hF.comp (continuous_const.mul continuous_subtype_val)

theorem integrable_harrisUnitarySmooth_compactOrbit (ν : Measure Kc) [IsFiniteMeasure ν]
    (a : C(Kc, ℂ)) (F : S∞) (z : Q) :
    Integrable (fun k => a k * F.val (rightTranslate Δ (k : G¹) z)) ν :=
  (a.continuous.mul (continuous_harrisUnitarySmooth_compactOrbit Δ F z)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The compact average of a smooth function, as a smooth function depending linearly on the
weight. -/
def harrisUnitarySmoothCompactAverage (ν : Measure Kc) [IsFiniteMeasure ν] (F : S∞) :
    C(Kc, ℂ) →ₗ[ℂ] S∞ where
  toFun a := ⟨harrisUnitaryCompactAverage Δ ν a F.val, harrisUnitaryCompactAverage_mem Δ ν a F⟩
  map_add' a b := by
    apply Subtype.ext
    funext z
    change ∫ k, (a k + b k) * F.val (rightTranslate Δ (k : G¹) z) ∂ν =
      (∫ k, a k * F.val (rightTranslate Δ (k : G¹) z) ∂ν) +
        ∫ k, b k * F.val (rightTranslate Δ (k : G¹) z) ∂ν
    simp_rw [add_mul]
    exact integral_add (integrable_harrisUnitarySmooth_compactOrbit Δ ν a F z)
      (integrable_harrisUnitarySmooth_compactOrbit Δ ν b F z)
  map_smul' c a := by
    apply Subtype.ext
    funext z
    change ∫ k, (c * a k) * F.val (rightTranslate Δ (k : G¹) z) ∂ν =
      c * ∫ k, a k * F.val (rightTranslate Δ (k : G¹) z) ∂ν
    simp_rw [mul_assoc]
    exact integral_const_mul c _

theorem harrisUnitarySmoothCompactAverage_val (ν : Measure Kc) [IsFiniteMeasure ν] (F : S∞)
    (a : C(Kc, ℂ)) (z : Q) :
    (harrisUnitarySmoothCompactAverage Δ ν F a).val z =
      ∫ k, a k * F.val (rightTranslate Δ (k : G¹) z) ∂ν :=
  rfl

/-- Right translation by the compact subgroup acts on compact averages by left translation of the
weight. -/
theorem harrisUnitarySmoothCompactAverage_leftRegular (ν : Measure Kc) [IsFiniteMeasure ν]
    [ν.IsMulLeftInvariant] (F : S∞) (h : Kc) (a : C(Kc, ℂ)) :
    R∞ h (harrisUnitarySmoothCompactAverage Δ ν F a) =
      harrisUnitarySmoothCompactAverage Δ ν F
        (Langlands.CompactRepresentativeWeights.leftRegular h a) := by
  apply Subtype.ext
  funext z
  change ∫ k, a k * F.val (rightTranslate Δ (k : G¹) (rightTranslate Δ (h : G¹) z)) ∂ν =
    ∫ k, a (h⁻¹ * k) * F.val (rightTranslate Δ (k : G¹) z) ∂ν
  rw [← integral_mul_left_eq_self (μ := ν)
    (fun k => a (h⁻¹ * k) * F.val (rightTranslate Δ (k : G¹) z)) h]
  simp only [inv_mul_cancel_left, rightTranslate_mul, Subgroup.coe_mul]

/-- Compact averaging of a fixed smooth function intertwines left translation of weights with
right translation by the compact subgroup. -/
def harrisUnitarySmoothCompactAverageIntertwiner (ν : Measure Kc) [IsFiniteMeasure ν]
    [ν.IsMulLeftInvariant] (F : S∞) :
    (Langlands.CompactRepresentativeWeights.leftRegular (K := Kc)).IntertwiningMap R∞ where
  toLinearMap := harrisUnitarySmoothCompactAverage Δ ν F
  isIntertwining' h := by
    apply LinearMap.ext
    intro a
    exact (harrisUnitarySmoothCompactAverage_leftRegular Δ ν F h a).symm

/-- The compact average against a weight with finite-dimensional left-translation span is
compact-finite. -/
theorem isFiniteVector_harrisUnitarySmoothCompactAverage (ν : Measure Kc) [IsFiniteMeasure ν]
    [ν.IsMulLeftInvariant] (F : S∞) {a : C(Kc, ℂ)}
    (ha : a ∈ Langlands.CompactRepresentativeWeights.finiteWeights) :
    FiniteVectors.IsFiniteVector R∞ (harrisUnitarySmoothCompactAverage Δ ν F a) :=
  (show FiniteVectors.IsFiniteVector Langlands.CompactRepresentativeWeights.leftRegular a
    from ha).map (harrisUnitarySmoothCompactAverageIntertwiner Δ ν F)

/-! ### The compact average in a square-integrable realization -/

omit [Fintype I] in
/-- Right translation `(z, k) ↦ z k` of the quotient by the compact subgroup is jointly
continuous. -/
theorem continuous_harrisUnitaryCompact_rightTranslate :
    Continuous fun p : Q × Kc => rightTranslate Δ (p.2 : G¹) p.1 := by
  have he : (fun p : Q × Kc => rightTranslate Δ (p.2 : G¹) p.1) =
      fun p => MulOpposite.op (p.2 : G¹) • p.1 := by
    funext p
    obtain ⟨z, g⟩ := p
    induction z using Quotient.inductionOn with
    | h x => rfl
  rw [he]
  exact continuous_smul.comp
    ((MulOpposite.continuous_op.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst)

variable [DiscreteTopology Δ]

/-- Functions agreeing almost everywhere on the quotient agree, for almost every point, at almost
every compact translate of that point: the right translations preserve the measure of a
square-integrable realization, and Tonelli's theorem applies on the product. -/
theorem ae_ae_harrisUnitaryCompact_rightTranslate_eq [CompactSpace Q]
    (L : HarrisUnitaryQuotientL2 n I d Δ) (ν : Measure Kc) [IsFiniteMeasure ν] {f g : Q → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[L.measure] g) :
    ∀ᵐ z ∂L.measure, ∀ᵐ k ∂ν,
      f (rightTranslate Δ ((k : Kc) : G¹) z) = g (rightTranslate Δ ((k : Kc) : G¹) z) := by
  have := L.finite
  have hact : Measurable fun p : Q × Kc => rightTranslate Δ (p.2 : G¹) p.1 :=
    (continuous_harrisUnitaryCompact_rightTranslate Δ).measurable
  let N : Set Q := {y | f y = g y}ᶜ
  have hN : MeasurableSet N := (measurableSet_eq_fun hf hg).compl
  have hN0 : L.measure N = 0 := ae_iff.1 hfg
  let S : Set (Q × Kc) := (fun p : Q × Kc => rightTranslate Δ (p.2 : G¹) p.1) ⁻¹' N
  have hS : MeasurableSet S := hact hN
  have hS0 : (L.measure.prod ν) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    have hslice : ∀ k : Kc, L.measure ((fun z : Q => (z, k)) ⁻¹' S) = 0 := by
      intro k
      have hpre : (fun z : Q => (z, k)) ⁻¹' S = (rightTranslate Δ (k : G¹)) ⁻¹' N := rfl
      rw [hpre, (harrisUnitaryQuotientL2_measurePreserving Δ L (k : G¹)).measure_preimage
        hN.nullMeasurableSet, hN0]
    simp only [hslice, lintegral_zero]
  have hae : ∀ᵐ p ∂(L.measure.prod ν), p ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with z hz
  filter_upwards [hz] with k hk
  simpa [S, N] using hk

/-- **The class of a compact average** is the Bochner integral of the compact orbit of the class:
`ι(F_a) = ∫_K a(k) R(k) ι(F) dν(k)`. -/
theorem smoothEmbedding_harrisUnitarySmoothCompactAverage [CompactSpace Q]
    (L : HarrisUnitaryQuotientL2 n I d Δ) (ν : Measure Kc) [IsFiniteMeasure ν] (F : S∞)
    (a : C(Kc, ℂ)) :
    L.smoothEmbedding (harrisUnitarySmoothCompactAverage Δ ν F a) =
      ∫ k, a k • L.rightAction (k : G¹) (L.smoothEmbedding F) ∂ν := by
  have := L.finite
  let act : Q → Kc → Q := fun z k => rightTranslate Δ (k : G¹) z
  have hact : Measurable fun p : Q × Kc => act p.1 p.2 :=
    (continuous_harrisUnitaryCompact_rightTranslate Δ).measurable
  let π : Kc →* (Lp ℂ 2 L.measure →L[ℂ] Lp ℂ 2 L.measure) :=
    L.rightAction.comp (harrisUnitaryCompact n I d).subtype
  have hnorm : ∀ (k : Kc) (f : Lp ℂ 2 L.measure), ‖π k f‖ = ‖f‖ := fun k f => by
    change ‖L.rightAction (k : G¹) f‖ = ‖f‖
    exact (LinearMap.norm_map_iff_inner_map_map (L.rightAction (k : G¹)).toLinearMap).mpr
      (L.inner_preserving (k : G¹)) f
  have hmeas : ∀ f : Lp ℂ 2 L.measure, AEStronglyMeasurable (fun k => π k f) ν := fun f => by
    change AEStronglyMeasurable (fun k : Kc => L.rightAction (k : G¹) f) ν
    exact ((L.orbit_continuous f).comp continuous_subtype_val).aestronglyMeasurable
  have hai : Integrable (a : Kc → ℂ) ν :=
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := Langlands.Analysis.integratedTranslationPointwise Q L.measure Kc ν act hact
    (fun k => harrisUnitaryQuotientL2_measurePreserving Δ L (k : G¹)) π hnorm hmeas
    (fun k f => L.rightAction_apply (k : G¹) f) a hai (L.smoothEmbedding F)
  have heq : (∫ k, a k • L.rightAction (k : G¹) (L.smoothEmbedding F) ∂ν) =
      Langlands.Analysis.integratedIsometricAction ν π hnorm hmeas a hai (L.smoothEmbedding F) :=
    rfl
  rw [heq]
  apply Lp.ext
  refine (L.smoothEmbedding_apply _).trans (Filter.EventuallyEq.symm (hp.2.trans ?_))
  have hF : Measurable (F.val) := by
    let _ := (hU).chartedSpace
    have hc : Continuous (fun g : G¹ => F.val (q g)) :=
      ((mem_harrisUnitarySmoothQuotient_iff Δ _).1 F.2).continuous
    exact ((leftQuotient_isOpenQuotientMap Δ).isQuotientMap.continuous_iff.2 hc).measurable
  filter_upwards [ae_ae_harrisUnitaryCompact_rightTranslate_eq Δ L ν
    (Lp.stronglyMeasurable (L.smoothEmbedding F)).measurable hF (L.smoothEmbedding_apply F)]
    with z hz
  rw [harrisUnitarySmoothCompactAverage_val]
  exact integral_congr_ae (hz.mono fun k hk => congrArg (fun w => a k * w) hk)

omit [DiscreteTopology Δ] in
/-- A compact average of a vector of a closed invariant subspace lies in that subspace. -/
theorem integral_harrisUnitaryCompact_rightAction_mem (L : HarrisUnitaryQuotientL2 n I d Δ)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (ν : Measure Kc) [IsFiniteMeasure ν]
    (a : C(Kc, ℂ)) {u : Lp ℂ 2 L.measure} (hu : u ∈ H) :
    ∫ k, a k • L.rightAction (k : G¹) u ∂ν ∈ H := by
  have := L.finite
  have : CompleteSpace H := hHc.completeSpace_coe
  have hint : Integrable (fun k : Kc => a k • L.rightAction (k : G¹) u) ν :=
    (a.continuous.smul ((L.orbit_continuous u).comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← Submodule.starProjection_eq_self_iff, ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change H.starProjection (a k • L.rightAction (k : G¹) u) = a k • L.rightAction (k : G¹) u
  rw [map_smul, Submodule.starProjection_eq_self_iff.2 (hHi _ _ hu)]

omit [DiscreteTopology Δ] in
/-- **Approximation by finite averages**: every vector of a square-integrable realization is
approximated by its compact averages against weights with finite-dimensional left-translation
span. Average first against a normalized bump near the identity (continuity of the orbit), then
replace the bump by a uniformly close finite weight (`dense_finiteWeights`). -/
theorem exists_finiteWeight_harrisUnitaryCompact_average_near (L : HarrisUnitaryQuotientL2 n I d Δ)
    (ν : Measure Kc) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] (u : Lp ℂ 2 L.measure) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a ∈ Langlands.CompactRepresentativeWeights.finiteWeights (K := Kc),
      ‖(∫ k, a k • L.rightAction (k : G¹) u ∂ν) - u‖ < ε := by
  have := L.finite
  have hnorm : ∀ (g : G¹) (f : Lp ℂ 2 L.measure), ‖L.rightAction g f‖ = ‖f‖ := fun g =>
    (LinearMap.norm_map_iff_inner_map_map (L.rightAction g).toLinearMap).mpr
      (L.inner_preserving g)
  let Fc : C(Kc, Lp ℂ 2 L.measure) :=
    ⟨fun k => L.rightAction (k : G¹) u, (L.orbit_continuous u).comp continuous_subtype_val⟩
  have hUn : {k : Kc | ‖Fc k - u‖ < ε / 2} ∈ 𝓝 (1 : Kc) := by
    refine IsOpen.mem_nhds (isOpen_lt (Fc.continuous.sub continuous_const).norm continuous_const) ?_
    change ‖L.rightAction ((1 : Kc) : G¹) u - u‖ < ε / 2
    simpa using half_pos hε
  obtain ⟨b, hbU, hb1, hbn⟩ :=
    Langlands.Archimedean.CompactSmoothAverage.exists_normalized_weight ν (1 : Kc) hUn
  have hb : ‖(∫ k, b k • Fc k ∂ν) - u‖ ≤ ε / 2 :=
    Langlands.Archimedean.CompactSmoothAverage.norm_integral_average_sub_le_of_support ν b Fc u
      hb1 hbn (fun k hk => (hbU k hk).le)
  set X : ℝ := ‖u‖ * ν.real univ with hX
  have hX0 : 0 ≤ X := mul_nonneg (norm_nonneg _) measureReal_nonneg
  set δ : ℝ := ε / 2 / (X + 1) with hδ
  have hδ0 : 0 < δ := div_pos (half_pos hε) (by linarith)
  obtain ⟨a, ha, hab⟩ := dense_harrisUnitaryCompact_finiteWeights.exists_dist_lt b hδ0
  refine ⟨a, ha, ?_⟩
  have hint (c : C(Kc, ℂ)) : Integrable (fun k => c k • Fc k) ν :=
    (c.continuous.smul Fc.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff : ‖(∫ k, a k • Fc k ∂ν) - ∫ k, b k • Fc k ∂ν‖ ≤ ‖a - b‖ * X := by
    rw [← integral_sub (hint a) (hint b)]
    have := norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun k => a k • Fc k - b k • Fc k) (C := ‖a - b‖ * ‖u‖)
      (Filter.Eventually.of_forall fun k => by
        rw [← sub_smul, norm_smul]
        change ‖a k - b k‖ * ‖L.rightAction (k : G¹) u‖ ≤ ‖a - b‖ * ‖u‖
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (a - b) k)
          (norm_nonneg _))
    rw [hX, ← mul_assoc]
    exact this
  have hab' : ‖a - b‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact hab
  have hsmall : ‖a - b‖ * X < ε / 2 := by
    calc ‖a - b‖ * X ≤ δ * X := mul_le_mul_of_nonneg_right hab'.le hX0
      _ < δ * (X + 1) := by nlinarith
      _ = ε / 2 := by rw [hδ]; field_simp
  calc ‖(∫ k, a k • L.rightAction (k : G¹) u ∂ν) - u‖
      = ‖((∫ k, a k • Fc k ∂ν) - ∫ k, b k • Fc k ∂ν) + ((∫ k, b k • Fc k ∂ν) - u)‖ := by
        congr 1
        change _ = ((∫ k, a k • L.rightAction (k : G¹) u ∂ν) -
          ∫ k, b k • L.rightAction (k : G¹) u ∂ν) +
            ((∫ k, b k • L.rightAction (k : G¹) u ∂ν) - u)
        abel
    _ ≤ ‖(∫ k, a k • Fc k ∂ν) - ∫ k, b k • Fc k ∂ν‖ + ‖(∫ k, b k • Fc k ∂ν) - u‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hdiff.trans_lt hsmall) hb
    _ = ε := add_halves ε

end Langlands.Shimura
