import Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts

/-! # Composition of convergent same-Levi intertwining integrals -/

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory

universe g v

/-- At an additive triple, the same-Levi operators that realize the integrals
for compatible measures compose. The right translations in the hypothesis
act on the inner quotient. -/
def SameLeviIntegralCompositionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M : Subgroup G} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ M V} {S : Set (LeviParabolic M)}
    {d : LeviParabolic M → LeviParabolic M → ℕ}
    [∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1)]
    [∀ P Q : LeviParabolic M, BorelSpace (WeylQuotient P.N Q.N 1)]
    {μ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1)}
    {J : SameLeviFamily M π} {P Q R : LeviParabolic M},
    IsClosed (M : Set G) → IsSmooth π → P ∈ S → Q ∈ S → R ∈ S →
    d P R = d P Q + d Q R → LeviParabolic.MeasuresCompatibleOn S d μ →
    (∀ n : Q.N, MeasurePreserving
      (QuotientIntegration.rightTranslate ((movedRadical P.N 1).subgroupOf Q.N) n)
        (μ P Q) (μ P Q)) →
    (∀ (f : P.toParabolic.sections π) (n : P.N) (x : G),
      P.toParabolic.eval π f (n * x) = P.toParabolic.eval π f x) →
    P.Realizes Q π (μ P Q) (J P Q) → Q.Realizes R π (μ Q R) (J Q R) →
    P.Realizes R π (μ P R) (J P R) →
    ∀ f, J P R f = J Q R (J P Q f)

end Langlands.Endoscopy.GenericIntertwining
