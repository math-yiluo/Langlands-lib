# Singleton descent in Harris Proposition 4.8 with multiplicity

`Langlands.Global.Harris.proposition48MultiplicitySingletonDescentSelectionTC`
proves `Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV}`.
For the given stable Mackey constituent `S` over `D`, it selects a weak
descent to `Q.E` that is a weak automorphic induction of `Q.ξ`.
[Statement](HarrisProposition48MultiplicityStatement.md)

The proof introduces Theorem 1.2 with multiplicity, totally complex cuspidal
spectral rigidity and totally complex cyclic stable descent as the target's
three premises. It applies `proposition48DescentTheorem12TwistReduction`
to the stable-descent premise to obtain the finite-order determinant twist
input. Every weak descent has regular highest weight by hypothesis, and
the finite-order twist preserves it in both rank parities.

The proof passes the twist input and the original three premises to
`proposition48DescentMultiplicityReduction` along with `henniartTwistingCharacter`
for the character of Henniart §5.12. The descent reduction applies Theorem 1.2
with multiplicity to the finite-order twist of a descent.
`proposition48DescentRestrictionCharacters` gives the weakly induced terms and
their Euler polynomial identity. `proposition48DescentPairPole` makes their
twisting exponents agree. The reduction then takes the `a`th root of the Euler
polynomials with constant term `1` and uses `proposition48DescentUntwist` to
recover induction from the original character `Q.ξ`.
[Descent reduction](HarrisProposition48DescentMultiplicityReduction.md)

## Source

G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres
Bordeaux 13 (2001), §§5.9–5.12, printed pp. 180–182. The cyclic descent and finite
character correction are in §5.9, the restriction, equality of exponents and
untwisting in §5.10, and the even-rank argument and twisting character in
§§5.11–5.12. Registered `henniart-2001-langlands-locale-gln-jtnb`, SHA-256
`c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
