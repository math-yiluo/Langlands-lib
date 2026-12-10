# Reduction of the torus common domain to the singularities of the intertwining operators

The module `Langlands.Covering.CentralCoverTorusCommonDomainReduction` reduces the
common-domain statement `CoverTorusCommonDomainStatement` to three inputs:

- Bernstein–Lapid, Theorem 2.3, on finite central coverings
  (`CoverEisensteinTheoremStatement`);
- the constant-term criterion `CoverTorusConstantTermCriterionStatement`;
- the level-uniform location of the singularities of the intertwining operators,
  `CoverTorusIntertwiningSingularitiesFor`.

It proves the reduction. It proves none of the three inputs, and so it does not prove
`CoverTorusCommonDomainStatement`.

## Statements and theorems

- `coverTorusCommonDomainStatementFor_of_singularities`: for one covering datum
  \(\pi : E \to G(\mathbb A_F)\) with lift \(\sigma\), with hypotheses
  `IsFiniteCentralCovering π` and `IsRationalLift π σ`, the first two inputs and
  `CoverTorusIntertwiningSingularitiesFor F G E π σ` give
  `CoverTorusCommonDomainStatementFor F G E π σ`.
- `CoverTorusCommonDomainReductionStatement`: the same implication as a proposition. It
  takes the first two inputs and then quantifies over every covering datum with a finite
  central covering and a rational lift. `coverTorusCommonDomainReduction` proves it.
- `coverTorusCommonDomainStatement_of_singularities`: the first two inputs and
  `CoverTorusIntertwiningSingularitiesFor` for every finite central covering with a
  rational lift give `CoverTorusCommonDomainStatement`. It applies
  `coverTorusCommonDomainStatement_iff_forall` (module
  `Langlands.Covering.CentralCoverPerCoveringStatements`: the statement is equivalent to
  `CoverTorusCommonDomainStatementFor` for every finite central covering with a rational
  lift) to the per-covering theorem.

`CoverTorusCommonDomainStatement` is stated in
`Langlands.Covering.CentralCoverTorusCommonDomainStatement`; the per-covering properties
`CoverTorusCommonDomainStatementFor`, `CoverTorusEisensteinCommonDomainStatementFor` and
`CoverTorusIntertwiningCommonDomainStatementFor` in
`Langlands.Covering.CentralCoverPerCoveringStatements`; the criterion and
`CoverTorusIntertwiningSingularitiesFor` in
`Langlands.Covering.CentralCoverTorusIntertwiningSingularities`; and
`CoverEisensteinTheoremStatement` in `Langlands.Covering.CentralCoverEisensteinStatements`.

The covering datum is the one shared by the per-covering properties: the number field
\(F\), the group scheme \(G\) with `IsAffineHom G.X.hom` and `IsAffine G.X.left`, the
topological group \(E\), and the homomorphisms \(\pi\) and \(\sigma\).

## The proof

Fix the covering datum, and let `roots` and \(Z\) be the roots and constant sets that
`CoverTorusIntertwiningSingularitiesFor` gives for a parabolic \(P\) with split torus
Levi, the further fixed data and an inducing character \(\chi\). Write
\(D\) = `rootHyperplaneFamilyComplement r hA hT roots Z`.

**Eisenstein series.** The Eisenstein part of the per-covering common domain does not
carry the instance `LocallyOfFiniteType G.X.hom`. The proof obtains it from the
smoothness of the connected reductive group \(G\) (`IsConnectedReductive.smooth`). By
`coverSmoothEisensteinMeromorphicContinuationFor_iff` it suffices to give one domain,
\(D\), and for each compact-finite section \(\varphi\) a continuation with domain of
holomorphy \(D\) in the sense of `IsCoverSmoothEisensteinContinuationOn`. For \(\varphi\):

1. The first part of `CoverEisensteinTheoremStatement`,
   `CoverEisensteinMeromorphicContinuationStatement`, gives a continuation \(E'\) of the
   Eisenstein series of \(\varphi\) satisfying `IsCoverEisensteinFrechetContinuation`: it
   agrees with the series for sufficiently regular parameters and is locally meromorphic
   into a Fréchet space of uniform moderate growth, with a domain of holomorphy that may
   depend on \(\varphi\). The section conditions it needs are read off from membership of
   \(\varphi\) in the compact-finite torus sections.
2. `rootHyperplaneFamilyComplement_isOpen_dense`, with the nonvanishing of the root
   functionals and the empty interiors of the closures of the \(Z_\beta\), shows that
   \(D\) is open and dense in every linear coordinate system.
3. `CoverTorusIntertwiningContinuationOn.mono` restricts the continuation of the
   intertwining operators from all compact-finite sections to \(\{\varphi\}\).
4. `CoverTorusConstantTermCriterionStatement` turns these into the required continuation
   of the Eisenstein series of \(\varphi\) on \(D\).

**Intertwining operators.** For a Weyl conjugation to an associated parabolic and a
conjugate character, `CoverTorusIntertwiningContinuationOn` for all compact-finite
sections, as given by the singularity property, provides the continuation and its values
on \(D\); this is `CoverSmoothIntertwiningMeromorphicContinuationFor` with domain \(D\).

The per-covering statement asks for a domain in each of its two parts separately, for each
\(P\), \(\chi\) and choice of the fixed data. The proof uses the same set \(D\) in both
parts. \(D\) depends on \(P\), \(\chi\) and the fixed data, but not on the section or its
level.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), pp.187–234, Theorem 2.3, p.191 (source
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`), for the input
  `CoverEisensteinTheoremStatement`.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*,
  Cambridge University Press, 1995, I.3.4 (printed p.45), II.1.7 (printed pp.91–93, the
  Proposition on p.92), IV.1.8 and IV.1.9 (printed p.140), for the constant-term criterion
  (sources
  `moeglin-waldspurger-1995-cuspidal-components`,
  `moeglin-waldspurger-1995-eisenstein-definitions`,
  `moeglin-waldspurger-1995-continuation-results`). The page of
  `Langlands.Covering.CentralCoverTorusIntertwiningSingularities`, where the criterion is
  stated, explains how it follows from these results; this module uses it only as a
  hypothesis.

The reduction itself is the observation that a domain of holomorphy common to the
intertwining operators of all sections is, through the constant term, common to the
Eisenstein series of all sections.
