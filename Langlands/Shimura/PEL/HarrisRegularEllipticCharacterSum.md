# The inverse discrete-series character sum on regular elliptic Harris stable classes

`Langlands.Shimura.KottwitzReal.harrisRegularEllipticCharacterSum` proves
`HarrisRegularEllipticCharacterSumStatement D C ρ`, stated in
`Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction`, for every
irreducible coefficient \(\rho\) of the Harris similitude group, in the universes of
that statement.

Fix the central character \(\chi\) of the coefficient and a Haar measure \(\mu\)
on the norm-one group. Take a packet member \(P_0\) and a representative \(\Theta\)
of its trace character in the sense of `RealRepresentation.IsRegularCharacterFunction`.
This function is continuous on the regular locus and transforms by \(\chi^{-1}\)
on the centre. For every smooth test function \(f\) with the prescribed split
central equivariance and compact support on the norm-one group, the integral of
\(f\Theta\) against \(\mu\) gives the operator trace. Let \(\gamma\) be regular
semisimple and elliptic. For the ordinary
representatives \(\gamma_i\) of its stable class supplied by any
`StableClassMeasures D C μ γ`, the theorem gives

\[
  \sum_i \Theta(\gamma_i^{-1}) = (-1)^{n-1} \operatorname{tr}\bigl(\xi(\gamma)\bigr),
\]

where \(\xi\) is the coefficient representation on \(\mathbb{C} \otimes_L W\).
The representatives are those of the full Harris
group as `StableClassMeasures` supplies them, and the character is that of the full
packet member. This is the character identity in Kottwitz's computation of the
regular elliptic terms.
[Kottwitz, proof of Lemma 3.1, p. 659](https://doi.org/10.1007/BF02100620)

## Proof

1. `harrisRegularEllipticCharacterSum_of_general` in
   `Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacter`
   derives the statement from Harish-Chandra's discrete-series character formula on
   the multiplier-one group \(H = \ker \nu\),
   `HarrisMultiplierOneDiscreteSeriesCharacterStatement D C`.
   [Harish-Chandra, Discrete series for semisimple Lie groups II, §41, Theorem 16](https://doi.org/10.1007/BF02392813)
   It passes through `harrisMultiplierOneWeylCharacter_of_general`, which turns that
   formula into `HarrisMultiplierOneWeylCharacterStatement`, and through
   `harrisEllipticCharacterWeylReduction`.
2. `harrisMultiplierOneDiscreteSeriesCharacterReduction` combines regularity
   on \(H\) and the compact Cartan formula. For the first input,
   `harrisMultiplierOneRegularCharacterReduction` specializes
   `Langlands.Archimedean.harishChandraRegularCharacter` to \(H\).
   For the second, `harrisMultiplierOneCompactCartanCharacter` applies
   `discreteSeriesCompactCartanCharacter` on the identity component of the
   Harris similitude group. In `harrisIdentityComponentCompactCartanReduction`
   one transfers the summand to that component, pulls the torus formula back
   to \(H\) and identifies the parameter up to permutation in each block
   by its infinitesimal character. Uniqueness for the prescribed trace
   normalization makes the formula valid for the character in the first input.

At one real place with signature \((1,1)\), the multiplier-one summand does not fill
the Hilbert space of a packet member. There the full character is the sum of the
characters of the two opposite summands. In `harrisEllipticCharacterWeylReduction`,
conjugation by an element of negative multiplier exchanges the two diagonal
orders, so one value on the full group accounts for both summand terms. Where all
multipliers are positive, the summand fills the space and its character is the full
character.
