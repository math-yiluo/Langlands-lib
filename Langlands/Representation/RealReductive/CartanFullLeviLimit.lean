import Langlands.Representation.RealReductive.CartanFullLeviDiscreteSeries
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.ReductiveRealizationNondegenerateLimit

/-! # Restriction of a nondegenerate limit to the zero Levi -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Carry a Hilbert representation of the norm-one group of the full Levi to
the zero Levi on the same Hilbert space. -/
def transportZeroGroupRepresentation
    (π : HilbertRepresentation.{v, w} P.leviGroup.zeroGroup) :
    HilbertRepresentation.{v, w} P.zeroLeviSubgroup :=
  π.comapEquiv P.leviZeroGroupEquiv.symm

/-- Transport from the norm-one group to the zero Levi preserves nondegenerate limits. -/
theorem isNondegenerateLimit_transportZeroGroupRepresentation (hL : P.leviGroup.IsInnerType)
    {π : HilbertRepresentation.{v, w} P.leviGroup.zeroGroup}
    (hπ : (P.leviGroup.zeroReductive hL).IsNondegenerateLimit π) :
    P.zeroLevi.IsNondegenerateLimit (P.transportZeroGroupRepresentation π) :=
  (P.leviGroup.zeroReductive hL).isNondegenerateLimit_toUnitsEquiv
    P.zeroLevi P.leviZeroGroupEquiv (fun _ => rfl) rfl hπ

/-- A nondegenerate limit modulo the split component of the full Levi restricts
to a nondegenerate limit on the zero Levi. -/
theorem isNondegenerateLimit_restrictToZeroLevi (hL : P.leviGroup.IsInnerType)
    {χ : P.leviGroup.splitComponent →* ℂˣ}
    {π : HilbertRepresentation.{v, w} P.leviSubgroup}
    (hπ : P.leviGroup.IsNondegenerateLimitModuloSplit hL χ π) :
    P.zeroLevi.IsNondegenerateLimit (π.restrictToZeroLevi P) :=
  P.isNondegenerateLimit_transportZeroGroupRepresentation hL hπ.2.2

end Langlands.RealReductive.ParabolicPair
