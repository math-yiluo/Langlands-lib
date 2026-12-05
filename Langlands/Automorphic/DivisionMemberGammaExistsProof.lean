import Langlands.Automorphic.DivisionMemberGammaExistsReduction
import Langlands.Automorphic.DivisionMemberLocalComponentProof
import Langlands.Automorphic.SimpleAlgebraGammaExistsProof

/-! # Local Godement–Jacquet gamma factors of the irreducible summands of `L²([G'])`

The theorem `divisionMemberGammaExists` proves `DivisionMemberGammaExistsStatement`: for a
central division algebra `A` over a number field `E`, an irreducible closed invariant subspace
`T` of `L²([G'])` with `G' = Aˣ`, a finite place `w` and a nontrivial unitary additive character
`ψ` of `E_w`, there are a nonzero rational function of `q_w^(-s)` and an additive Haar measure
on `E_w ⊗[E] A` that form a Godement–Jacquet gamma factor (`IsMemberGammaFactor`) for the
member coefficients of `T` at `w` (Godement–Jacquet 1972, Theorem 3.3).

The proof applies `divisionMemberGammaExistsReduction` to the two theorems
`simpleAlgebraGammaExists` (gamma factors for the irreducible admissible representations of the
units of a central simple algebra over a finite extension of `ℚ_p`) and
`divisionMemberLocalComponent` (the member coefficients of `T` at `w` are matrix coefficients of
one irreducible admissible representation of `(E_w ⊗[E] A)ˣ`). -/

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

/-- **Godement–Jacquet (1972), Theorem 3.3, for the local components of the irreducible summands
of `L²([G'])`.** The proposition `DivisionMemberGammaExistsStatement` holds. -/
theorem divisionMemberGammaExists : DivisionMemberGammaExistsStatement :=
  divisionMemberGammaExistsReduction simpleAlgebraGammaExists divisionMemberLocalComponent

end Langlands.Automorphic.DivisionHeckeClass
