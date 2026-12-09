# Laumon's twist-equivariant rank shift of ℓ-adic Swan strata

The module `Langlands.Correspondence.HenniartLadicTwistBijectionProof` proves
`Langlands.Henniart.LaumonLadicTwistBijectionStatement` (module
`Langlands.Correspondence.HenniartLadicStatement`) as `Langlands.Henniart.laumonLadicTwistBijection`,
at all universes `u uV` of the statement. The statement is Laumon (1987), Théorème (2.4.3)(i)
b)–c), printed p. 163, in the form used by Henniart (1988), §4.3, printed p. 510.

For a finite field `𝓀`, a prime `ℓ` invertible in `𝓀`, an embedding `ι` of `ℚ̄_ℓ` into `ℂ`,
`k : ℕ` and `s ≥ 1`, write `X = 𝓀((t))` and `Ω` for its separable closure. The theorem gives a
bijection `Φ` from the irreducible ℓ-adic classes of rank `k + 1` and Swan exponent `s` onto
those of rank `k + s + 1` and Swan exponent `s` that commutes with twisting by every continuous
unramified ℓ-adic character `χ`: the twist of a class of Swan exponent `s` again has Swan exponent
`s`, and `Φ(ρ ⊗ χ) = Φ(ρ) ⊗ χ`.

## Proof

The theorem is the implication `Langlands.Henniart.Laumon.laumonLadicTwistBijection_of_localFourier`
(`Langlands.Correspondence.Laumon.LocalFourierCompletedTwist`), which derives the statement from
`LocalFourierEquivalenceStatement`, `LocalFourierZeroInfinityRankSwanStatement`,
`LocalFourierConcentrationStatement` and `LocalFourierUnramifiedTwistStatement` by transporting
the local Fourier transform `F^(0,∞')` to a functor on simple lisse sheaves over `X` (its Markdown
page describes the construction), applied to:

1. `Laumon.localFourierEquivalence` (`Langlands.Correspondence.Laumon.LocalFourierEquivalenceProof`):
   `F^(0,∞')` is an equivalence onto the lisse sheaves at the dual infinity with slopes `< 1`;
2. `Laumon.localFourierZeroInfinityRankSwan`
   (`Langlands.Correspondence.Laumon.LocalFourierZeroInfinityRankSwanProof`): rank `r + s` and Swan
   conductor `s` of `F^(0,∞')` of an input of rank `r` and Swan conductor `s`;
3. `Laumon.localFourierConcentration` (`Langlands.Correspondence.Laumon.LocalFourierConcentrationProof`):
   Laumon (2.4.2.2), which supplies a compatible system;
4. `Laumon.localFourierUnramifiedTwist` (`Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwistProof`):
   the local Fourier transforms commute with unramified twists.

`#print axioms laumonLadicTwistBijection` reports `propext`, `Classical.choice` and `Quot.sound`.
