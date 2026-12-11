import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Representation.Archimedean.HarishChandraCentralTestTransposition
import Langlands.Representation.Archimedean.HarishChandraEllipticCoordinateEquation
import Langlands.Representation.RealReductive.TensoringTrace
import Langlands.Representation.RealReductive.ZeroGroupHaar

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {χ : R.splitComponent →* ℂˣ}

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

namespace RealReductiveGroup

/-- View the right enveloping derivative of a manifold test as a full slice test. -/
def fullSliceRightEnvelopingTest (R : RealReductiveGroup A G)
    {χ : R.splitComponent →* ℂˣ} (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (z : R.envelopingCenter) (q : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) :
    TestFunction R χ :=
  let t := rightRegularTestEnvelopingAction (R.chartEnvelopingHom z.val) q
  ⟨t.val, (R.mem_testFunction_of_fullSlice h₀ hs).mpr t.property⟩

/-- When a density agrees with a smooth test around the support of a full slice test,
central differentiation in the pairing acts on that local representative. -/
theorem integral_fullSliceEnvelopingTest_mul_of_eqOn
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (hR : R.IsInnerType)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥) (z : R.envelopingCenter)
    (f : TestFunction R χ) (q : ManifoldTestFunction I G)
    {V : Set G} {T : R.zeroGroup → ℂ}
    (hq : ∀ g : R.zeroGroup, (g : G) ∈ V → q.val g = T g)
    (hf : tsupport f.val ⊆ V) :
    (∫ g : R.zeroGroup, (R.fullSliceEnvelopingTest h₀ hs z.val f).val g * T g ∂μ) =
      ∫ g : R.zeroGroup, f.val g * (R.fullSliceRightEnvelopingTest (χ := χ) h₀ hs z q).val g ∂μ := by
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let e := R.fullSliceEquiv h₀
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hR μ
  let : ν.IsMulRightInvariant := Langlands.QuotientIntegration.isMulRightInvariant_map e μ
  have hp : MeasurePreserving e μ ν := ⟨e.continuous.measurable, rfl⟩
  let a := R.chartEnvelopingHom z.val
  let p := R.fullSliceManifoldTest h₀ hs f
  let b := leftRegularTestEnvelopingAction I a p
  let d := rightRegularTestEnvelopingAction a q
  have ha : ∀ u, Commute a u := by
    intro u
    obtain ⟨v, rfl⟩ := R.chartEnvelopingHom_surjective u
    have hv : Commute z.val v := (Subalgebra.mem_center_iff.mp z.property v).symm
    exact hv.map R.chartEnvelopingHom
  have hb : tsupport b.val ⊆ V :=
    (tsupport_leftRegularTestEnvelopingAction_subset I a p).trans hf
  change (∫ g : R.zeroGroup, b.val g * T g ∂μ) =
    ∫ g : R.zeroGroup, p.val g * d.val g ∂μ
  calc
    _ = ∫ g : R.zeroGroup, b.val g * q.val g ∂μ := by
      apply integral_congr_ae (ae_of_all μ fun g => ?_)
      by_cases hg : (g : G) ∈ V
      · rw [hq g hg]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hg (hb h)), zero_mul, zero_mul]
    _ = ∫ g : G, b.val g * q.val g ∂ν :=
      hp.integral_comp e.toHomeomorph.isClosedEmbedding.measurableEmbedding
        (fun g : G => b.val g * q.val g)
    _ = ∫ g : G, p.val g * d.val g ∂ν := by
      rw [show (fun g => b.val g * q.val g) = (fun g => q.val g * b.val g) from
        funext fun _ => mul_comm _ _,
        show (fun g => p.val g * d.val g) = (fun g => d.val g * p.val g) from
          funext fun _ => mul_comm _ _]
      exact (harishChandraCentralTestTransposition ν inferInstance inferInstance
        (R.hasInnerComplexAdjoint hR) a ha q p).symm
    _ = _ := (hp.integral_comp e.toHomeomorph.isClosedEmbedding.measurableEmbedding
      (fun g : G => p.val g * d.val g)).symm

end RealReductiveGroup

namespace TensoringCharacterProjector

set_option backward.isDefEq.respectTransparency false in
/-- On tests supported where a manifold test represents the tensor character,
the tensoring image has trace given by the right central derivative of the representative. -/
theorem hasTraceOn_of_localTensorCharacter
    {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {ρδ : Representation ℂ R.maximalCompact (harishChandraSpace R δ.toFrechet)}
    {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
    {ζ : R.envelopingCenter →ₐ[ℂ] ℂ} {J : Type i} {ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ}
    (p : TensoringCharacterProjector (R := R) (π := π) (F := F) ρδ dδ ζ ψ)
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (f : TestFunction R χ) (hf : IsTraceClass (integratedOperator δ μ f))
    (q : ManifoldTestFunction I G) {V : Set G} (hfV : tsupport f.val ⊆ V)
    (hq : ∀ g : R.zeroGroup, (g : G) ∈ V →
      q.val g = Θ g * Matrix.trace (F.finiteDimensionalMatrix (g : G))) :
    HasTraceOn δ.action R.zeroGroup μ f.val
      (∫ g : R.zeroGroup, f.val g *
        (R.fullSliceRightEnvelopingTest (χ := χ) h₀ hs p.centerElement q).val g ∂μ) := by
  rw [← R.integral_fullSliceEnvelopingTest_mul_of_eqOn μ hR h₀ hs p.centerElement f q hq hfV]
  exact p.hasTraceOn_of_traceClass hR h₀ hs hδ hΘ f hf

end TensoringCharacterProjector

end Langlands.RealReductive
