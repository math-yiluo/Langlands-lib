import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType

/-! # Fine presentations of discrete-series induction constituents -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Every irreducible unitary constituent of imaginary normalized induction from a
unitary discrete series of a cuspidal zero Levi has a fine basic presentation with
imaginary exponent. This is the constituent consequence of Shelstad 1983, §3.7,
printed pp. 3.19–3.22, with the fineness criterion of §3.6. -/
def DiscreteSeriesInductionFineConstituentsStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (η : P.ComplexDual)
    (π : HilbertRepresentation.{v, w} G),
    R.IsConnectedRealPoints → P.IsCuspidal → P.zeroLevi.IsIrreducibleDiscreteSeries σ →
    σ.IsUnitary → (∀ a : P.splitPart, (η a).re = 0) → π.IsIrreducible → π.IsUnitary →
    (let initial := P.normalizedInduction σ η
     ∃ e : π.Space →ₗᵢ[ℂ] initial.Space, ∀ g x, e (π.action g x) = initial.action g (e x)) →
    ∃ (Q : ParabolicPair R) (δ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
      (ν : Q.ComplexDual), Q.IsCuspidal ∧ Q.IsFineBasicData δ ν ∧
      (∀ a : Q.splitPart, (ν a).re = 0) ∧
      let induced := Q.normalizedInduction δ ν
      ∃ e : π.Space ≃ₗᵢ[ℂ] induced.Space, ∀ g x, e (π.action g x) = induced.action g (e x)

end Langlands.RealReductive
