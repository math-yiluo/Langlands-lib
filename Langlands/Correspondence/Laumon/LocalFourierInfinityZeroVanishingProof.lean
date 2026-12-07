import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroVanishingInputs
import Langlands.Correspondence.Laumon.FourierFiniteCyclesProof
import Langlands.Correspondence.Laumon.FourierLocalRankProof

/-!
# Infinity-to-zero local Fourier vanishing for slopes at least one

Proof of `LocalFourierInfinityZeroVanishingStatement` (Laumon 1987, (2.5.4), p. 167, for the
phases `(∞,0')` and `(∞',0)`): the implication `localFourierInfinityZeroVanishing_of_inputs`
applied to the finite-target vanishing-cycle comparison `fourierFiniteVanishingCycles`
(Proposition (2.3.2.1)) and the Fourier local rank formulas `fourierLocalRank`
(Proposition (2.3.1.1)).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Infinity-to-zero local Fourier vanishing** (Laumon 1987, (2.5.4), p. 167): for a
nontrivial character `ψ`, the local Fourier transform `F^{(∞,0')}_ψ(V)` vanishes for every
lisse input `V` at `∞` whose slopes are all at least one, and `F^{(∞',0)}_ψ(V)` vanishes for
every lisse input `V` at `∞'` with the same slope bound. -/
theorem localFourierInfinityZeroVanishing : LocalFourierInfinityZeroVanishingStatement.{u} :=
  localFourierInfinityZeroVanishing_of_inputs fourierFiniteVanishingCycles fourierLocalRank

end Langlands.Henniart.Laumon
