import Langlands.Representation.CuspidalSupport.BernsteinInductionRestrictionAssembly
import Langlands.Representation.CuspidalSupport.BernsteinDecompositionProof
import Langlands.Representation.CuspidalSupport.BernsteinBlockCharacterizationProof

/-! # Bernstein decomposition, induction and restriction (Renard VI.7.3, Proposition), proof

For a standard parabolic `P_J = M_J N_J` of a standard family and a cuspidal datum `a` of `G`,
normalized induction `i_{P_J}^G` sends the smooth representations of `M_J(F)` fibred over the
inertial class `[a]` into the saturated Bernstein block of `[a]`, and the normalized Jacquet
functor `r_{P_J}^G` sends that block into the representations fibred over `[a]`.

The proof applies the published conditional assembly
`bernsteinInductionRestriction_of_decomposition_and_characterization` to the published proofs
of its two premises: the Bernstein decomposition theorem of Renard VI.7.2
(`bernsteinDecomposition`, at the carrier universe `max uF uV`) and the characterizations of a
Bernstein block of the Proposition of VI.7.2 (`bernsteinBlockCharacterization`).
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.7.3, Proposition, for the standard parabolics `P_J = M_J N_J` of a standard
family, at the saturated carrier universe `max uF uV`: `i_{P_J}^G` sends every smooth
representation of `M_J(F)` fibred over the inertial class of a cuspidal datum `a` into the
saturated Bernstein block of that class, and `r_{P_J}^G` sends every member of that block to a
representation fibred over it. The field universe `uF` and the carrier universe `uV` are
arbitrary and independent; no hypothesis is added to the statement. -/
theorem bernsteinInductionRestriction : BernsteinInductionRestrictionStatement.{uF, uV} :=
  bernsteinInductionRestriction_of_decomposition_and_characterization.{uF, uV}
    bernsteinDecomposition.{uF, max uF uV}
    bernsteinBlockCharacterization.{uF, uV}

end Langlands.CuspidalSupport
