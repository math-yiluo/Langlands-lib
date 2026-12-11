import Langlands.Representation.Archimedean.HarishChandraRegularEigenfunction
import Langlands.Representation.Archimedean.HarishChandraRadialConjugationTrace
import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.FullSliceRegularCharacterConjugation
import Langlands.Representation.RealReductive.TensoringCharacterPairing
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # The central projector on local regular character representatives -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
local notation "Z" => R.envelopingCenter
local notation "L" => leftRegularTestEnvelopingAction (G := G) I

/-- A compact test agreeing with a full-slice character in a regular neighborhood. -/
structure FullSliceCharacterTest (h₀ : R.zeroGroup = ⊤) (Θ : R.zeroGroup → ℂ) (b : G) where
  neighborhood : Opens G
  mem_neighborhood : b ∈ neighborhood
  subset_regular : (neighborhood : Set G) ⊆ R.regularSet
  test : Test
  eqOn : EqOn (test : G → ℂ) (Θ ∘ (R.fullSliceEquiv h₀).symm) neighborhood

section Haar

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
  {π : HilbertRepresentation.{v, w} G} {Θ : R.zeroGroup → ℂ}
  (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)

local notation "e" => R.fullSliceEquiv h₀
local notation "m" => μ.map e

include hs in
omit [μ.IsHaarMeasure] in
private theorem integrable_fullSliceCharacterTest (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (f : Test) : Integrable (fun g => f.val g * Θ ((e).symm g)) m := by
  apply (e).toHomeomorph.measurableEmbedding.integrable_map_iff.mpr
  have hf := (R.mem_testFunction_of_fullSlice h₀ hs (χ := χ)).mpr f.property
  have he (g : R.zeroGroup) : (e).symm ((e) g) = g := (e).symm_apply_apply g
  change Integrable (fun g : R.zeroGroup => f.val ((e) g) * Θ ((e).symm ((e) g))) μ
  simp only [he]
  exact hΘ.2.1 f.val hf

include hs in
/-- A full-slice character of an irreducible unitary representation admits a smooth
compact representative near every regular point. -/
theorem exists_fullSliceCharacterTest (hR : R.IsInnerType) (hirr : π.IsIrreducible)
    (hunit : π.IsUnitary) (hΘ : IsRegularCharacterFunction π χ μ Θ)
    {b : G} (hb : R.IsRegular b) : Nonempty (FullSliceCharacterTest h₀ Θ b) := by
  let : T2Space G := R.t2Space
  let : SecondCountableTopology G := R.secondCountableTopology
  let : (m).IsHaarMeasure := (e).isHaarMeasure_map μ
  let σ : IrreducibleUnitaryHilbertRepresentation.{v, w} G R.maximalCompact :=
    { Space := π.Space
      action := π.action
      continuous_action := π.continuous_action
      unitary := hunit
      irreducible := hirr
      admissible := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit }
  have htrace (f : Test) : IsTraceClass (σ.integratedAction I m f) ∧
      operatorTrace (σ.integratedAction I m f) = R.fullSliceCharacterPairing h₀ μ Θ f := by
    have hf := (R.mem_testFunction_of_fullSlice h₀ hs (χ := χ)).mpr f.property
    obtain ⟨T, hT, htr, hI⟩ := hΘ.2.2 f.val hf
    have heq : σ.integratedAction I m f = T := by
      apply ContinuousLinearMap.ext
      intro x
      rw [σ.integratedAction_apply I m f x, (hI x).2]
      exact ((e).toHomeomorph.measurableEmbedding.integral_map
        (μ := μ) (fun g => f.val g • π.action g x))
    have hmap := (e).toHomeomorph.measurableEmbedding.integral_map
      (μ := μ) (fun g => f.val g * Θ ((e).symm g))
    change R.fullSliceCharacterPairing h₀ μ Θ f =
      ∫ g : R.zeroGroup, f.val ((e) g) * Θ ((e).symm ((e) g)) ∂μ at hmap
    rw [heq, htr]
    exact ⟨hT, hmap.symm⟩
  let htc (f : Test) := (htrace f).1
  let T := σ.characterTraceLinear I m htc
  have hLocal : HasSmoothLocalHaarDensityOn I T m R.regularSet := by
    intro x hx
    obtain ⟨V, hxV, _, ψ, hψ, hT⟩ :=
      σ.hasSmoothLocalHaarDensityOn_characterTraceLinear I (R.isHarishChandraClass hR) m htc
        x (R.isHarishChandraRegular_of_isRegular hR hx)
    refine ⟨⟨(V : Set G) ∩ R.regularSet, V.isOpen.inter R.isOpen_regularSet⟩,
      ⟨hxV, hx⟩, inter_subset_right, ψ, hψ.mono inter_subset_left, ?_⟩
    exact fun f hf => hT f (hf.trans inter_subset_left)
  have hcont : ContinuousOn (Θ ∘ (e).symm) R.regularSet :=
    hΘ.1.comp (e).symm.continuous.continuousOn (fun _ hx => hx)
  obtain ⟨V, hbV, hV, f, hf⟩ := hLocal.exists_test_eqOn m hcont
    (fun φ _ => ⟨integrable_fullSliceCharacterTest h₀ hs hΘ φ, (htrace φ).2⟩) hb
  exact ⟨⟨V, hbV, hV, f, hf⟩⟩

namespace FullSliceCharacterTest

variable {h₀ hs} {b : G}

include hs in
/-- Agreement on the regular neighborhood preserves conjugation invariance there. -/
theorem isConjugationInvariantNear (q : FullSliceCharacterTest h₀ Θ b)
    (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    IsConjugationInvariantNear (q.test : G → ℂ) b := by
  refine ⟨q.neighborhood, q.neighborhood.isOpen, q.mem_neighborhood, fun x y hx hy => ?_⟩
  rw [q.eqOn hy, q.eqOn hx]
  exact R.fullSliceCharacter_conj h₀ hs hΘ y
    (fun g hg => (R.isRegular_conjugate_iff y g).mpr hg) (q.subset_regular hx)

include hs in
/-- If the left central derivative gives the target character pairing, then the
right central derivative of the local test gives the target value. -/
theorem central_value_eq_of_pairing (q : FullSliceCharacterTest h₀ Θ b)
    (hR : R.IsInnerType) {δ : HilbertRepresentation.{v, w} G}
    {χδ : R.splitComponent →* ℂˣ} {Θδ : R.zeroGroup → ℂ}
    (hδ : IsRegularCharacterFunction δ χδ μ Θδ) (z : Z)
    (hpair : ∀ φ : Test,
      R.fullSliceCharacterPairing h₀ μ Θ (L (R.expChartEnvelopingEquiv z.val) φ) =
        R.fullSliceCharacterPairing h₀ μ Θδ φ) :
    rightEnvelopingEvaluation b q.test (R.expChartEnvelopingEquiv z.val) =
      Θδ ((e).symm b) := by
  let : T2Space G := R.t2Space
  let : SecondCountableTopology G := R.secondCountableTopology
  let : (m).IsHaarMeasure := (e).isHaarMeasure_map μ
  let z' := R.expChartEnvelopingEquiv z.val
  have hz' (a) : Commute z' a := by
    obtain ⟨c, rfl⟩ := R.expChartEnvelopingEquiv.surjective a
    have hzc : Commute z.val c := (Subalgebra.mem_center_iff.mp z.property c).symm
    exact hzc.map R.expChartEnvelopingEquiv
  have hc : ContinuousOn (Θδ ∘ (e).symm) q.neighborhood :=
    (hδ.1.comp (e).symm.continuous.continuousOn (fun _ hx => hx)).mono q.subset_regular
  apply eqOn_rightRegularTestEnvelopingAction_of_local_pairing m
    (R.isMulRightInvariant_of_isHaarMeasure m) (R.hasInnerComplexAdjoint hR)
    q.neighborhood.isOpen q.test hc z' hz' _ q.mem_neighborhood
  intro φ hφ
  refine ⟨integrable_fullSliceCharacterTest h₀ hs hδ φ, ?_⟩
  rw [integral_test_eq_of_eqOn m q.eqOn (L z' φ)
    ((tsupport_leftRegularTestEnvelopingAction_subset I z' φ).trans hφ)]
  exact hpair φ

end FullSliceCharacterTest
end Haar

variable {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]

/-- A compact smooth representative of the tensor product character has right
central derivative equal to the character of the tensoring image. -/
theorem TensoringCharacterProjector.exists_localCharacterTest [ConnectedSpace G]
    {A : Type i} {ρδ : Representation ℂ R.maximalCompact (harishChandraSpace R δ.toFrechet)}
    {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
    {χ : Z →ₐ[ℂ] ℂ} {ψ : A → Z →ₐ[ℂ] ℂ}
    (P : TensoringCharacterProjector (R := R) (δ := δ) (π := π) (F := F) ρδ dδ χ ψ)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χδ χπ : R.splitComponent →* ℂˣ}
    {Θδ Θπ : R.zeroGroup → ℂ} (hΘδ : IsRegularCharacterFunction δ χδ μ Θδ)
    (hΘπ : IsRegularCharacterFunction π χπ μ Θπ) (hirr : π.IsIrreducible)
    (hunit : π.IsUnitary) {b : G} (hb : R.IsRegular b) :
    ∃ f : Test, (f : G → ℂ) =ᶠ[𝓝 b]
        (fun g => Θπ ((R.fullSliceEquiv h₀).symm g) * Matrix.trace (F.finiteDimensionalMatrix g)) ∧
      IsConjugationInvariantNear (f : G → ℂ) b ∧
      rightEnvelopingEvaluation b f (R.expChartEnvelopingEquiv P.centerElement.val) =
        Θδ ((R.fullSliceEquiv h₀).symm b) := by
  let hR := R.isInnerType_of_connectedSpace
  obtain ⟨q⟩ := exists_fullSliceCharacterTest h₀ hs hR hirr hunit hΘπ hb
  let c (g : G) := Matrix.trace (F.finiteDimensionalMatrix g)
  let f : Test := ⟨fun g => q.test.val g * c g,
    contDiff_mul.comp_contMDiff
      (q.test.contMDiff.prodMk_space (R.contMDiff_trace_finiteDimensionalMatrix F)),
    q.test.hasCompactSupport.mul_right⟩
  let Θ (g : R.zeroGroup) := Θπ g * c g
  have hEq : EqOn (f : G → ℂ) (Θ ∘ (R.fullSliceEquiv h₀).symm) q.neighborhood :=
    fun g hg => congrArg (· * c g) (q.eqOn hg)
  let q' : FullSliceCharacterTest h₀ Θ b :=
    ⟨q.neighborhood, q.mem_neighborhood, q.subset_regular, f, hEq⟩
  have hTensor := R.isRegularCharacterFunction_tensorFiniteDimensional F h₀ hs hΘπ
  exact ⟨f, hEq.eventuallyEq_of_mem (q.neighborhood.isOpen.mem_nhds q.mem_neighborhood),
    q'.isConjugationInvariantNear (hs := hs) hTensor,
    q'.central_value_eq_of_pairing (hs := hs) hR hΘδ P.centerElement
      (P.fullSliceCharacter_pairing_eq hδ h₀ hs hΘδ hΘπ)⟩

end Langlands.RealReductive
