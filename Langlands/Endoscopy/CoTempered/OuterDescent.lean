import Langlands.Endoscopy.CoTempered.RawContinuation

/-! # Restriction of the final reflection to an intermediate summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology GenericIntertwining MeasureTheory

universe g r v v₀

/-- KMSW Lemma 2.7.2 for the final reflection, as used in the proof of AGIKMS
Lemma 6.2.1. The maximal and refined integrals converge on a common region and
are multiplied by one common normalizer. If both normalized composites are
continuous at zero, the operators at zero intertwine the inclusion of the
maximal induction. This holds also after composing with induced extensions
compatible with the two inclusions. -/
def OuterDescentStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    {P M N : Subgroup G} {D : OuterParabolic P M N} (R : Reflection D),
    IsClosed (R.fine.M : Set G) →
    ∀ [MeasurableSpace N] [BorelSpace N]
      [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
      [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
      (μ : Measure N) [μ.IsHaarMeasure]
      (ν : Measure R.maximalDomain) (ν₀ : Measure R.refinedDomain)
      (u₀ : N → R.fine.N),
      (∀ n, R.Same n (u₀ n)) →
      MeasurePreserving (fun n : N => Quotient.mk _ n) μ ν →
      MeasurePreserving (fun n => Quotient.mk _ (u₀ n)) μ ν₀ →
      ∀ (F : ℂ → Fiber.{g,r} G) (H : Charts F) (K : ∀ s, Raw (F s))
        (B : ∀ s, (F s).Bottom) (c : ℂ → ℂ),
        (∃ z : ℂ, ∀ᶠ s in 𝓝[≠] z, Nonempty ((K s).Convergent.{g,r,v,v₀} R ν ν₀)) →
        H.RawRegular K →
        (∀ᶠ s in 𝓝[≠] (0 : ℂ), (K s).Multiplied (B s) (c s) (c s)) →
        (∀ f (l : Module.Dual ℂ (F 0).right.P₀.Sec),
          ContinuousAt (fun s =>
            l (H.bottom s (B s ((F s).left.includeImage (H.source s f))))) 0 ∧
          ContinuousAt (fun s =>
            l (H.bottom s ((F s).right.includeImage ((F s).maximal (H.source s f))))) 0) →
        (∀ f, B 0 ((F 0).left.includeImage f) = (F 0).right.includeImage ((F 0).maximal f)) ∧
          ∀ (eD : (F 0).right.P₀.act.IntertwiningMap (F 0).left.P₀.act)
            (eO : (F 0).wI.act.IntertwiningMap (F 0).I.act),
            (∀ f, eD ((F 0).right.includeImage f) = (F 0).left.includeImage (eO f)) →
            ∀ f, eD (B 0 ((F 0).left.includeImage f)) =
              (F 0).left.includeImage (eO ((F 0).maximal f))

end Langlands.Endoscopy.CoTempered.MainDiagram
