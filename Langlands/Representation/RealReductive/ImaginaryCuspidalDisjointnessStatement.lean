import Langlands.Representation.RealReductive.RefinedStandardInductionStatement

/-! # Disjointness for imaginary cuspidal induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The inducing data of two imaginary discrete-series inductions sharing an
irreducible Hilbert source are conjugate by a maximal compact element. -/
def ImaginaryCuspidalDisjointnessStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (P Q : ParabolicPair R)
    (δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup)
    (ε : HilbertRepresentation.{v, max v w} Q.zeroLeviSubgroup)
    (ν : P.ComplexDual) (μ : Q.ComplexDual),
    P.IsCuspidal → Q.IsCuspidal →
    P.zeroLevi.IsIrreducibleDiscreteSeries δ → Q.zeroLevi.IsIrreducibleDiscreteSeries ε →
    (∀ H, (ν H).re = 0) → (∀ H, (μ H).re = 0) →
    ∀ τ : HilbertRepresentation.{v, max v w} G, τ.IsIrreducible →
      (∃ f : τ.Space →L[ℂ] (P.normalizedInduction δ ν).Space, Function.Injective f ∧
        ∀ g x, f (τ.action g x) = (P.normalizedInduction δ ν).action g (f x)) →
      (∃ f : τ.Space →L[ℂ] (Q.normalizedInduction ε μ).Space, Function.Injective f ∧
        ∀ g x, f (τ.action g x) = (Q.normalizedInduction ε μ).action g (f x)) →
      IsKConjugateCuspidalData P δ ν Q ε μ

end Langlands.RealReductive
