import Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts

/-! # A product criterion for unramified intertwining families -/

namespace Langlands.Endoscopy.GenericIntertwining

universe g v t

/-- For a finite set of parabolics with a fixed closed Levi, continuous
projection and valuation data suffice for the product law of unramified
meromorphic families of a smooth representation, with the quotient measure
and realization hypotheses in `HasUnramifiedProducts`. -/
def UnramifiedProductCriterionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {ι : Type t} (std : ι → Parabolic G) (i : ι)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (std i).M V)
    {n : ℕ} (H : (std i).M →* Multiplicative (Fin n → ℤ)) (q : ℝ),
    IsSmooth π → IsClosed ((std i).M : Set G) → Continuous H →
    (∀ j, IsClosed ((std j).P : Set G) ∧ Continuous (std j).split.projection) →
    (parabolicsWithLevi std (std i).M).Finite → HasUnramifiedProducts std i π H q

end Langlands.Endoscopy.GenericIntertwining
