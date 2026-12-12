# Casselman's inequalities at the ends of inducing data

`Langlands.AllFieldBZ.Classification.InductionEndpointCriterionStatement F T`
is a derived form of the square-integrability criterion. This module states it
without proof. The field package has arbitrary characteristic, and `T` supplies
its nonarchimedean local field structure. For positive rank `n`, take an
irreducible smooth complex representation `π` of `GL_n`. Its carrier and those
of all inducing factors lie in `Type (max uF uV)`.

The analytic side is `JacquetLanglands.IsEssentiallySquareIntegrable` for
`π.representation`, using a real determinant twist and square-integrability
of absolute matrix coefficients modulo the centre. The other side tests every
embedding in a normalized product of irreducibles along an upper standard
parabolic with at least two blocks. For the scalar characters `ω_i` and
ranks `n_i` put

\[
  s_i=\log |\omega_i(\varpi)|/n_i
\]

at the chosen uniformizer. The requirement is `s_first < s_last`.
The indices are specified by `i.val = 0`, `j.val + 1 = B.length` and `i < j`.
An exponent `e_i` defined by the norm `|·|^(n_i e_i)` has
`s_i = -e_i log q`. Thus the real exponent of the first factor must be
strictly larger than that of the last. The test makes no assertion about
comparing interior blocks.

## Derivation and source

Casselman, *Introduction to the theory of admissible representations of
p-adic reductive groups*, Theorem 4.4.6 and the preceding paragraph, printed
p. 45, `casselman-1995-admissible-representations`, SHA-256
`78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`,
uses generalized central characters of Jacquet modules and a unitary central
character. The inverse half modulus there is included in normalized Jacquet
restriction here.

The following explains the extra reductions implicit in this formulation.
By admissibility and Schur's lemma one can normalize the central character
by a real determinant twist, which adds the same constant to every `s_i`.
After normalization the weighted sum of the `s_i` is zero. Frobenius
reciprocity converts an embedding into an irreducible tensor quotient of
the Jacquet module. The first and penultimate prefix tests on this quotient
give `s_first < 0 < s_last`, using a uniformizer on each prefix and units
elsewhere. Conversely, in two blocks the endpoint comparison together with
the zero weighted sum gives the first prefix test. Each central exponent
of a maximal parabolic can be detected on an irreducible quotient of its
finite-length generalized central summand, which factors into irreducibles
on the blocks. Reciprocity then furnishes the tested embedding. Transitivity
restricts all prefix exponents to these maximal parabolics. The prefix
uniformizers generate the closed negative chamber modulo central elements
and block units, with at least one positive multiplicity off the central
direction. This accounts for the strict inequality in the source.
