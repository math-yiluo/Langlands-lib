import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallAdjoint
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylSmooth

/-! # Analytic properties of the unnormalized integral on an admissible curve -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open Filter Function _root_.Topology Set MeasureTheory
open scoped _root_.Topology

universe u v b c

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}

attribute [local instance high] ParabolicPair.smoothInductionUniformSpace
  ParabolicPair.smoothInductionTopology

namespace Wall

/-- The consequences of continuation needed for adjointness and removal of poles. -/
def CurveRegularity (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) : Prop :=
  MeromorphicTests A ∧ (∀ a, ∀ᶠ z in 𝓝[≠] a, ContinuousTestsAt A z) ∧ ∀ a, Poles A a

variable {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {a t : ℂ} {D : ArchimedeanFactors.WallSpectrum}

theorem CurveRegularity.adjointAlong (hA : CurveRegularity A) (hB : CurveRegularity B)
    (ha : a.re = 0) (h : ∀ᶠ w in 𝓝[≠] t, ReflectedPairing A B w) : AdjointAlong A B a :=
  adjointAlong_of_reflected ha hA.1 hB.1 h (hA.2.1 a) (hB.2.1 a)

theorem CurveRegularity.specialize (hA : CurveRegularity A) (hB : CurveRegularity B)
    (ha : a.re = 0) (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (hp : ContinuousAt p a) (hq : ContinuousAt q a)
    (h : ∀ᶠ w in 𝓝[≠] t, ReflectedPairing A B w) (hc : Plancherel D A B a) :
    ∃ S T, SpecialValue A D.forward a S ∧ SpecialValue B D.backward a T ∧
      LeftInverse T S ∧ RightInverse T S ∧
      ∀ᶠ z in 𝓝 a, LeftInverse (normalized B D.backward a T z) (normalized A D.forward a S z) ∧
        RightInverse (normalized B D.backward a T z) (normalized A D.forward a S z) :=
  hc.specialize ha hσ hτ hp hq (hA.2.2 a) (hB.2.2 a) (hA.adjointAlong hB ha h)

end Wall

namespace WeylLift.Continuation

open Wall

variable {w : WeylLift P Q} [MeasurableSpace w.domain] {μ : Measure w.domain}
    (J : w.Continuation σ μ)

theorem continuousTestsAt (hp : J.AdmissibleMap p) {z : ℂ} (hz : p z ∈ J.domain) :
    ContinuousTestsAt (fun t => J.value (p t)) z := by
  intro x y F L
  have hd := (J.regular F y L).differentiableOn.differentiableAt (J.isOpen_domain.mem_nhds hz)
  exact hd.continuousAt.comp (hp.1.continuous.continuousAt (x := z))

set_option maxHeartbeats 800000 in
theorem poles (hσ : σ.IsUnitary) (hp : J.AdmissibleMap p) (a : ℂ) :
    Poles (fun t => J.value (p t)) a := by
  intro F
  obtain ⟨j, hj⟩ := J.cover (p a)
  let U := p ⁻¹' w.shiftedRegion μ j
  have ho : IsOpen U := (J.isOpen j).preimage hp.1.continuous
  let g := fun z => inPicture (p a) (w.parameter (p a)) (J.num j (p z)) F
  let c := J.den j ∘ p
  have hd : Differentiable ℂ c := (J.entire j).comp hp.1
  refine HasPoleBound.of_denominator (g := g) (c := c) ho hj ?_
    (hd.differentiableOn.analyticOnNhd isOpen_univ a (mem_univ _)) ?_ ?_
  · intro L
    have hs := J.regular_smooth (y := w.parameter (p a)) (L := L.toLinearMap)
      hσ (.flat F) L.continuous j
    exact hs.comp hp.1.differentiableOn (fun _ hz => hz)
  · intro he
    obtain ⟨z, hn, hz⟩ := ((hp.eventually_ne j a).and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hn hz
  · filter_upwards [hp.eventually_mem a, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hj)] with z hz hU
    dsimp only [g, c, Function.comp_apply]
    rw [← J.clear j hz hU, inPicture_smul]

theorem curveRegularity (hσ : σ.IsUnitary) (hp : J.AdmissibleMap p) :
    CurveRegularity (fun t => J.value (p t)) := by
  refine ⟨?_, ?_, J.poles hσ hp⟩
  · exact fun x y F L z => (J.regular F y L).meromorphicOn_curve hp z (mem_univ z)
  · exact fun a => (hp.eventually_mem a).mono fun _ hz => J.continuousTestsAt hp hz

end WeylLift.Continuation

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
