import Langlands.Correspondence.Laumon.LocalFourierComparison

/-!
# Exactness of the local Fourier transforms from their concentration in degree one

Laumon proves exactness of the three local Fourier transforms on lisse inputs (Théorème (2.4.3)
(i)(a), (ii)(a), (iii)(a), printed pp. 163–164) in (2.5.1), printed p. 165, from Proposition
(2.4.2.2), printed p. 163: the vanishing cycles of the kernel of a lisse input are concentrated in
degree one, so the long exact cohomology sequence of a triangle of inputs breaks into short exact
sequences in degree one. This module states that implication as
`LocalFourierExactReductionStatement`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Exactness from concentration** (Laumon 1987, (2.5.1), printed p. 165):
`LocalFourierConcentrationStatement` implies `LocalFourierExactStatement`, in the same
universe `u`. -/
def LocalFourierExactReductionStatement : Prop :=
  LocalFourierConcentrationStatement.{u} → LocalFourierExactStatement.{u}

end Langlands.Henniart.Laumon
