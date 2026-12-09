import Langlands.Correspondence.Laumon.LocalFourierEquivalenceProof
import Langlands.Correspondence.Laumon.LocalFourierCompletedTwist
import Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwistProof

/-!
# Laumon's twist-equivariant rank shift of ℓ-adic Swan strata

Proof of `LaumonLadicTwistBijectionStatement` (Laumon (1987), Théorème (2.4.3)(i) b)–c);
Henniart (1988), §4.3): the implication `Laumon.laumonLadicTwistBijection_of_localFourier` of
`Langlands.Correspondence.Laumon.LocalFourierCompletedTwist` applied to
`Laumon.localFourierEquivalence` (module `Langlands.Correspondence.Laumon.LocalFourierEquivalenceProof`),
`Laumon.localFourierZeroInfinityRankSwan` (module
`Langlands.Correspondence.Laumon.LocalFourierZeroInfinityRankSwanProof`),
`Laumon.localFourierConcentration` and `Laumon.localFourierUnramifiedTwist`.
-/

universe u uV

namespace Langlands.Henniart

/-- **Laumon's twist-equivariant rank shift** (Laumon (1987), Théorème (2.4.3)(i) b)–c);
Henniart (1988), §4.3): over the Laurent-series field of a finite field `𝓀` and for a prime
`ℓ` invertible in `𝓀`, for `s ≥ 1` there is a bijection from the irreducible ℓ-adic classes of
rank `k + 1` and Swan exponent `s` onto those of rank `k + s + 1` and Swan exponent `s`
commuting with unramified twists (`LaumonLadicTwistBijectionStatement`); from
`Laumon.laumonLadicTwistBijection_of_localFourier` and the proofs of its four premises. -/
theorem laumonLadicTwistBijection : LaumonLadicTwistBijectionStatement.{u, uV} :=
  Laumon.laumonLadicTwistBijection_of_localFourier Laumon.localFourierEquivalence
    Laumon.localFourierZeroInfinityRankSwan Laumon.localFourierConcentration
    Laumon.localFourierUnramifiedTwist

end Langlands.Henniart
