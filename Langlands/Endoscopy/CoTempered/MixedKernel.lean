import Langlands.Endoscopy.TwistedGL.StandardDescent
import Langlands.Representation.Whittaker.FunctionalExactness
import Langlands.BaseChange.TwistedCharacter.Exactness

/-! Whittaker normalization on the kernel in the mixed exact sequence of AGIKMS. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Whittaker TwistedGL MeasureTheory BaseChange HarmonicAnalysis
universe g r t

/-- For a generic irreducible kernel and a non-generic quotient, the normalized
operator on the standard module restricts to the normalized kernel action.
The quotient action is specified by Arthur descent. -/
def MixedKernelStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] {θ : G ≃* G} {N : Subgroup G} {χ : N →* ℂˣ}
    {U : Type t} [AddCommGroup U] [Module ℂ U]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}
    (hd : IsAdmissible δ) (hi : IsAdmissible I) (hp : IsAdmissible π)
    (j : δ.IntertwiningMap I) (q : I.IntertwiningMap π),
    Function.Injective j → Function.Surjective q → j.toLinearMap.range = q.toLinearMap.ker →
    δ.IsIrreducible → (∀ ℓ : functionals N χ π, ℓ = 0) →
    ∀ {Ωd : functionals N χ δ} {Ωi : functionals N χ I}
      (S : WhittakerTwist θ δ Ωd) (T : WhittakerTwist θ I Ωi),
      (∀ ℓ : functionals N χ δ, ∃ c : ℂ, ℓ = c • Ωd) →
      ∀ A : W ≃ₗ[ℂ] W, IsArthurDescent π T A →
        (∀ x, T.op (j x) = j (S.op x)) ∧
        twistedDistribution μ I hi T.op.toLinearMap =
          twistedDistribution μ δ hd S.op.toLinearMap + twistedDistribution μ π hp A.toLinearMap

end Langlands.Endoscopy.CoTempered
