# Uniqueness of convergent Eisenstein series from their cuspidal components

`Langlands.Global.eisensteinRegularUniqueness` proves
`Langlands.Global.EisensteinRegularUniquenessStatement.{u}` at arbitrary universe `u`.
For a fixed finite family of inducing functions and competing Weyl data, one
regularity threshold works for every coefficient vector. If the cuspidal
projections of the differences in the statement have support among the competing
labels, the automorphic function equals the corresponding linear combination of
Eisenstein series. [Statement](AdelicEisensteinRegularUniquenessStatement.md)

## Proof

The Lean proof applies `eisensteinRegularUniqueness_of`. It supplies the uniform
cuspidal expansion and the automorphy of the convergent series directly through
`eisensteinUniformCuspidalExpansion` and `eisensteinRegularAutomorphy`.
The remaining three inputs come from the following compositions.
[Uniform expansion](AdelicEisensteinUniformCuspidalExpansionProof.md),
[regular automorphy](AdelicEisensteinRegularAutomorphyProof.md)

- `cuspidalExponentAscent_of_boundedness` uses boundedness of the relevant
  constant terms, parabolic cuspidal vanishing and constant-term automorphy.
  `leadingCuspidalInjectivityReduction` combines the resulting exponent ascent
  with the same vanishing criterion to obtain injectivity.
  [Exponent ascent](AdelicCuspidalExponentNonexistenceReduction.md),
  [injectivity](AdelicLeadingCuspidalInjectivityReduction.md)
- `cuspidalProjectionExistenceReduction` obtains automorphic projections from
  the Levi cusp-form majorant, parabolic cuspidal vanishing, the reproducing
  kernel and continuous cuspidal projections. The proof combines arithmetic
  Harish-Chandra finiteness with `parabolicLeviCenterRestriction` to obtain
  Harish-Chandra finiteness on parabolic quotients. This gives the automorphic
  exponent decomposition. Together with constant-term automorphy, projection
  existence and vanishing, it gives the cuspidal projection decomposition by
  `cuspidalProjectionDecompositionReduction`.
  [Projection existence](AdelicCuspidalProjectionExistenceReduction.md),
  [parabolic finiteness](../Automorphic/GroupSchemeHarishChandraParabolicReduction.md),
  [exponent decomposition](AdelicAutomorphicExponentDecompositionReduction.md),
  [projection decomposition](AdelicCuspidalProjectionDecompositionReduction.md)
- `parameterTwistCenterFiniteReduction` uses the same Levi center restriction
  to give center finiteness of each twist. `parameterTwistAutomorphy_of_centerFinite`
  supplies its automorphy.
  [Twist center finiteness](AdelicParameterTwistCenterFiniteReduction.md),
  [twist automorphy](AdelicParameterTwistAutomorphyReduction.md)

The reduction chooses the threshold from the expansion and automorphy bounds and
from Weyl chamber separation for the finitely many fixed shifts. All these bounds
are chosen before the coefficients. Along each standard parabolic, additivity of
cuspidal projection identifies the contribution of the twisted inducing family.
For the Eisenstein sum, the uniform expansion identifies the possible remaining
exponents through the norm-one Levi cusp tests. Independence of the generalized
character eigenspaces isolates each exponent in these tests. Weyl chamber
separation excludes the competing labels from the leading components. The two
automorphic functions therefore have common leading cuspidal components, so
injectivity gives their equality.
[Uniqueness reduction](AdelicEisensteinRegularUniquenessReduction.md)

## Provenance

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024), §6.10, p. 209, give the uniqueness assertion
(6.22) for the cuspidal condition (6.21). The comparison uses the scalar
pairings of (6.8), Corollary 6.10 and the Weyl separation of Lemma 6.8.
Theorem 6.3 supplies injectivity of the leading cuspidal components.
The Lean proof uses these ingredients in the finite-family form and requires
only the stated support condition on the projections.
[Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
