# Candidate existence from the spaced exact-stabilizer inputs

`Langlands.Henniart.CandidateExistenceExactStabilizerSpacedTCReductionStatement`
packages the single-field construction in Henniart (2000), Theorem 3.1 and
§§3.3–3.8, using a restricted form of Harris's Proposition 4.8. The construction
uses CM data whose maximal totally real subfield has even degree and whose
Hecke character has spaced infinity weights.

## Hypotheses

1. `Global.Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP}`
   gives Harris's weak automorphic induction, regular algebraicity, conjugate
   self-duality and supercuspidality at the auxiliary place. Its datum requires
   `HasExactWeilStabilizer` for the full auxiliary character after restriction
   to the Weil group of the local normal closure. It also requires even degree
   over `ℚ` of the maximal totally real subfield of the base. Above each
   archimedean place of the base, the ratio of any two distinct components of
   the inducing Hecke character differs from every rotation power `(z/z̄)^k`
   with `|k| ≤ 1`. For components
   with integer rotation exponents, the exponents are at least two apart.
2. `ClassFieldTheory.Global.RelativeWeilGroup.AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP}`
   supplies the finite-place normalized parabolic induction from unitarizable
   supercuspidals for weakly associated pairs in the relative setting of
   Henniart's Theorem 2.4.
3. `Global.PoleComparison.RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP}`
   supplies the certified local pole comparisons of Corollary 2.4 and Lemma
   2.8 for an arithmetic class family and a nontrivial local additive character.
   `relativePolePairing` gives the generated positive isometry from these
   comparisons.
4. `Global.PoleComparison.HenniartCompositeMapTCStatement.{0, uK, uW, uP, uE}`
   gives the properties of §3.8 for that isometry transported back to the
   local field along the completion isomorphism.

The last three inputs are the totally complex forms used in
`CandidateExistenceExactStabilizerTCReductionStatement`. The base constructed
in §3.3 is CM and hence totally complex. The finite-level local relative
class-formation input of the earlier reduction is supplied by
`Langlands.ClassFieldTheory.Local.localRelativeClassFormation.{0}`.

## Conclusion

`CandidateExistenceStatement.{uK, uW, 0, uE, uQ}` gives a candidate for every
homomorphism `q` from the absolute Galois group of a p-adic field `K` to a finite
group `Q`. The candidate is a `ℤ`-linear equivalence from a submodule of the
unitary Weil lattice of `K` onto a submodule of the unitary supercuspidal
lattice. Its domain contains the entire `unitaryFiniteFactoringSupported K q`
submodule. It satisfies `LatticeMap.HenniartProperties`, including the
isometry, degree, dual, twist, rank-one and determinant compatibilities and
the matching pair L- and epsilon factors. The rank-one and determinant
clauses use geometric reciprocity. The pair-factor clauses use each nontrivial
additive character and the self-dual measure normalization. This is the
candidate-existence step of §3.8. Choice independence is a separate assertion
in §4.

The universes `uK`, `uW`, `uP`, `uE` and `uQ` are those of the local field,
Weil representations, global presentations, local-constant assignment and
finite target group, respectively. The number fields and the local
automorphic lattice use universe `0`.

## Source correspondence

Henniart (2000), §3.3, adjoins a split real quadratic field to the totally
real fields in the construction. The maximal totally real subfield of the
resulting CM base therefore has even degree. In §3.4(3), Henniart prescribes
the exact stabilizer of the auxiliary norm-pullback character on the
valuation-ring units of the local normal closure. Every element fixing the
full character fixes its restriction to those units. The subgroup over the
inducing field fixes the full character by norm invariance. Henniart's unit
condition therefore implies exactness for the full character, which is the
test in Harris's equation (4.12) and in `HasExactWeilStabilizer` via local
reciprocity. Harris uses (4.12) as a sufficient condition for general
position in Proposition 4.8. The prescribed character at the original
place is recovered up to unramified twist in §3.7. Integral Brauer induction
then gives the subgroup containment used by Theorem 3.1. The pairing in
§2.8 and the transport in §3.8 give the candidate map.

Henniart (2001), §5.1, also includes the split real quadratic field.
Sections 5.5–5.6 describe the geometric input with multiplicity and the
parity issue in automorphic induction. Section 5.7 specifies distinct
infinity exponents over each embedding of the base. Choosing the initial
integers in Henniart (2000), Lemma 3, at distance at least two gives the
spacing required by the regular-highest-weight hypothesis in
`Harris1998Theorem12CuspidalMultiplicityStatement`. Lemma 1 multiplies these
integers by a positive integer and the finite-order character in Lemma 2
is trivial at the complex places, so both operations preserve the spacing.
The Library realizes the even real degree in `henniartHarrisDatumSpaced`
and the exact-stabilizer character with spaced exponents in
`harrisDatumCharacterRealizationExactStabilizerSpaced`. The implication
combines these choices with the single-field construction of §§3.3–3.8.

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), 439–455. Theorem 2.4 and its
  corollary, p. 445 (PDF p. 7), §2.8, pp. 447–448 (PDF pp. 9–10), and
  Theorem 3.1 and §§3.3–3.8, pp. 448–451 (PDF pp. 10–13).
  `henniart-2000-simple-proof`,
  SHA-256 `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), 177–210. Proposition 4.8, p. 201
  (PDF p. 25), and equation (4.12), p. 204 (PDF p. 28).
  `harris-1998-local-langlands`,
  SHA-256 `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*,
  J. Théor. Nombres Bordeaux 13 (2001), 167–187. §5.1, p. 177 (PDF p. 12),
  and §§5.5–5.7, pp. 178–180 (PDF pp. 13–15).
  `henniart-2001-langlands-locale-gln-jtnb`,
  SHA-256 `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
