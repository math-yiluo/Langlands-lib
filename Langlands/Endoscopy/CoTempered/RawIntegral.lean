import Langlands.Endoscopy.CoTempered.RadicalComparison
import Langlands.Endoscopy.GenericIntertwining.WeylProduct

/-! # Restriction of a convergent intertwining integral to an induced submodule -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MeasureTheory

universe g v v₀

namespace Reflection
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M N : Subgroup G} {D : OuterParabolic P M N}
  (R : Reflection D)

abbrev outer (D : OuterParabolic P M N) : Parabolic G := ⟨P, M, N, D.split, D.closedRadical⟩
abbrev inner : Parabolic G := ⟨R.fine.P, R.fine.M, R.fine.N, R.fine.split, R.fine.closed⟩

abbrev onOuter : Lift (outer D) (outer D) := ⟨R.w, R.maximal⟩
abbrev onInner : Lift R.inner R.inner := ⟨R.w, R.refined⟩

/-- The inclusions from the same inducing embedding, evaluated at the identity
in the second variable before and after Weyl translation. -/
structure Inclusions (π : SmoothRep.{0,g,v} ℂ M) (σ : SmoothRep.{0,g,v₀} ℂ R.fine.M) where
  j : π.representation.IntertwiningMap (R.fine.inside σ).representation
  injective : Function.Injective j
  left : ((outer D).ind π.representation).IntertwiningMap (R.inner.ind σ.representation)
  right : ((outer D).ind (R.onOuter.act π.representation)).IntertwiningMap
    (R.inner.ind (R.onInner.act σ.representation))
  left_eval : ∀ f x, (left f).1.1 x = (j (f.1.1 x)).1.1 1
  right_eval : ∀ f x, (right f).1.1 x = (j (f.1.1 x)).1.1 1

end Reflection

/-- On the common domain of convergence, the unnormalized operators agree
through the two inclusions. The measure on the first quotient comes from Haar
measure on the maximal radical. -/
def RawIntegralStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    {P M N : Subgroup G} {D : OuterParabolic P M N} (R : Reflection D),
    IsClosed (R.fine.M : Set G) →
    ∀ [MeasurableSpace N] [BorelSpace N]
      [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
      [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
      (μ : Measure N) [μ.IsHaarMeasure]
      (ν : Measure R.maximalDomain) (ν₀ : Measure R.refinedDomain)
      (e : R.maximalDomain ≃ₜ R.refinedDomain),
      MeasurePreserving (fun n : N => Quotient.mk _ n) μ ν →
      (∀ (n : N) (n₀ : R.fine.N), R.Same n n₀ → e (Quotient.mk _ n) = Quotient.mk _ n₀) →
      MeasurePreserving e ν ν₀ →
      ∀ (π : SmoothRep.{0,g,v} ℂ M) (σ : SmoothRep.{0,g,v₀} ℂ R.fine.M)
        (i : R.Inclusions π σ)
        (J : ((Reflection.outer D).ind π.representation).IntertwiningMap
          ((Reflection.outer D).ind (R.onOuter.act π.representation)))
        (J₀ : (R.inner.ind σ.representation).IntertwiningMap
          (R.inner.ind (R.onInner.act σ.representation))),
        R.onOuter.Realizes π.representation ν J → R.onInner.Realizes σ.representation ν₀ J₀ →
        ∀ f, J₀ (i.left f) = i.right (J f)

end Langlands.Endoscopy.CoTempered.MainDiagram
