import Langlands.BaseChange.Unitary.SimilitudeIwahori
import Langlands.BaseChange.Unitary.SimilitudeElementaryTrace

/-!
# Iwahori-fixed vectors and unramified principal series of local similitude groups

The statement of the theorem of Borel and Casselman for the similitude model: an
irreducible admissible representation of the similitude group with a nonzero vector fixed
by the standard Iwahori subgroup is a subquotient of a normalized unramified principal
series.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v w x

/-- **Iwahori-fixed vectors detect unramified principal series** for the similitude group
of a similitude model: an irreducible admissible complex representation with a nonzero
vector fixed by the standard Iwahori subgroup `C.iwahori` is a subquotient of the
normalized smooth induction `C.unramifiedPrincipalSeries χ` of some unramified character
`χ` of the diagonal torus. -/
def SimilitudeIwahoriPrincipalSeriesStatement : Prop :=
  ∀ {S : Type u} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {n : ℕ}
    [NeZero n] (C : SimilitudeModel.{v, w} S n) {V : Type x} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ C.G V),
    IsAdmissible ρ → ρ.IsIrreducible → fixedVectors ρ C.iwahori ≠ ⊥ →
      C.IsUnramifiedPrincipalSeriesSubquotient ρ

end Langlands.BaseChange.Unitary
