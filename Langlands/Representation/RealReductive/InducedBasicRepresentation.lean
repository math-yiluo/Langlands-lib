import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InducedRepresentation

/-!
# The basic representations `π_{δ,ν}` of real reductive groups

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, a parabolic pair `P` of `R` with
zero Levi group `M = P.zeroLeviSubgroup`, a Hilbert representation `δ` of `M` and
`ν ∈ 𝔞_ℂ^* = P.ComplexDual`, this module defines

* `P.basicRepresentation δ ν`, the representation `π_{δ,ν} = Ind_{MAN}^G(δ ⊗ e^ν ⊗ 1)`: by
  definition the normalized induced representation `P.normalizedInduction δ ν` of the module
  `InducedRepresentation` (Knapp 1986, Ch. VII, §1, (7.2), printed p. 168);
* `basicRepresentation_eq`, the equality `P.basicRepresentation δ ν = P.normalizedInduction δ ν`,
  which holds by definition.

The definition applies to every `δ` and `ν`. The data `(P, δ, ν)` of the basic representations
are singled out by the predicates `IsBasicData` and `IsFineBasicData` of the module
`BasicRepresentation`; for fine basic data with `G` the real points of a connected reductive
group, these are the representations that Clozel–Delorme 1990, printed p. 194, call basic.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- **The basic representation** `π_{δ,ν} = Ind_{MAN}^G(δ ⊗ e^ν ⊗ 1)`: the normalized induced
representation `P.normalizedInduction δ ν` (Knapp 1986, Ch. VII, §1, (7.2), printed p. 168). It is
defined for every Hilbert representation `δ` of `M = P.zeroLeviSubgroup` and every
`ν ∈ 𝔞_ℂ^*`; the data of the basic representations are those satisfying `IsBasicData`, and,
for `G` the real points of a connected reductive group, the finer data of Clozel–Delorme 1990,
printed p. 194, are those satisfying `IsFineBasicData`. -/
def basicRepresentation (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) : HilbertRepresentation.{v, max v w} G :=
  P.normalizedInduction δ ν

/-- The basic representation is the normalized induced representation, by definition. -/
theorem basicRepresentation_eq (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) : P.basicRepresentation δ ν = P.normalizedInduction δ ν :=
  rfl

end ParabolicPair

end Langlands.RealReductive
