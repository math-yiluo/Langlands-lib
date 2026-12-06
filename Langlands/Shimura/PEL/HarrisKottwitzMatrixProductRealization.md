# The product realization as a signature-matrix realization

Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, §1, p. 655, identifies the real points of the
multiplier-one group with a product of unitary groups; on p. 657 he specifies
the discrete-series packet by the central and infinitesimal characters of the
contragredient coefficient. With the signatures of Harris and Taylor, *The
Geometry and Cohomology of Some Simple Shimura Varieties*, §I.7, Lemma I.7.1(2),
pp. 52–53 (with the sign of the Hermitian form reversed), there is one
distinguished factor of signature \((n-1,1)\) and the other factors are
positive definite. This module assembles the
product action `harrisMatrixProductAction n d R τ` of
`HarrisKottwitzMatrixProductHilbert` and its Lie action
`harrisMatrixProductLie n d R τ dτ` of `HarrisKottwitzMatrixProductLie`, the
tensor-product realization of a supplied distinguished realization \(R\) and
compact-complement type \((\tau,d\tau)\), into a
`HarrisMatrixRealRepresentation`, and shows that taking the
\(\tau\)-multiplicity space of `HarrisKottwitzMatrixMultiplicityRepresentation`
recovers the distinguished realization.

Notation: \(U\) is `HarrisUnitaryGroup n I d`, \(U_1\) the distinguished factor
`HarrisUnitaryGroup n Unit ()`, \(J\) the compact complement
`harrisMatrixCompactComplement n d`, \(\iota\colon U_1\to U\) the factor
inclusion `harrisFactorInclusion`, and \(e\colon U_1\times J\to U\),
\((a,c)\mapsto\iota(a)c\), the continuous group isomorphism
`harrisMatrixUnitaryProductEquiv`. \(R\) is a realization of the distinguished
factor (`HarrisMatrixRealRepresentation.{0,h} n Unit ()`) on the Hilbert space
\(V\), \(\tau\colon J\to M_m(\mathbb C)\) a monoid homomorphism,
\(d\tau\colon\mathfrak g\to M_m(\mathbb C)\) a complex Lie algebra homomorphism
from `HarrisUnitaryLieAlgebra n I`, and \(H\) the \(L^2\) sum of \(m\) copies of
\(V\) (`PiLp 2`), on which \(g\) with \(e^{-1}(g)=(a,c)\) acts by
\((g x)_i=\sum_l\tau(c)_{il}R(a)x_l\).

## Schur's lemma for matrices

`matrix_mem_range_scalar_of_commute`: if \(\tau\colon G\to M_m(\mathbb C)\) is a
monoid homomorphism whose only stable subspaces of \(\mathbb C^m\) are \(0\) and
\(\mathbb C^m\), then every matrix commuting with all \(\tau(c)\) is scalar.
The proof uses Burnside's theorem in the form
`Langlands.Plancherel.FiniteMatrixOpenness.matrix_irreducible_iff_adjoin_eq_top`
(the matrices \(\tau(c)\) generate \(M_m(\mathbb C)\) as an algebra), so such a
matrix commutes with every matrix unit and is scalar by
`Matrix.mem_range_scalar_of_commute_single`.

## The realization

`harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad` is the
signature-matrix realization with space \(H\), action
`harrisMatrixProductAction n d R τ` and Lie action
`harrisMatrixProductLie n d R τ dτ`. Its hypotheses are those under which
`HarrisKottwitzMatrixProductHilbert` and `HarrisKottwitzMatrixProductLie` prove
the fields: \(m>0\); \(\tau\) continuous; the only \(\tau\)-stable subspaces of
\(\mathbb C^m\) are \(0\) and \(\mathbb C^m\); for every tangent curve \(\gamma\)
of \(X\in\mathfrak g\) (`IsHarrisUnitaryTangent`), each entry of
\(t\mapsto\tau(e^{-1}(\gamma(t))_2)\) has derivative the corresponding entry of
\(d\tau(X)\) at \(0\); and \(\tau(c_k)\,d\tau(X)=d\tau(\mathrm{Ad}(k)X)\,\tau(c_k)\)
for \(k\) in the compact testing subgroup `harrisUnitaryCompact n I d`, with
\(c_k\) the \(J\)-component of \(e^{-1}(k)\).

## Square-integrability

`isHarrisMatrixDiscreteSeries_harrisMatrixProduct` (with `[Finite I]`): for Haar
measures \(\omega\) on \(U\), \(\mu\) on \(U_1\), \(\nu\) on \(J\), if \(R\)
satisfies the discrete-series test `IsHarrisMatrixDiscreteSeries` for \(\mu\) and
\(\tau\) is continuous with unitary values, then the product action satisfies it
for \(\omega\). Unitarity is `inner_harrisMatrixProductAction`. For compact-finite
vectors \(x,y\) (whose coordinates are \(K_1\)-finite by
`isFiniteVector_harrisMatrixProduct_iff`), the coefficient at \(\iota(a)c\) is
\(\sum_{i,l}\tau(c)_{il}\langle x_i,R(a)y_l\rangle\). Each term is the product
of a bounded function of \(c\) (continuous on the compact group \(J\)) and an
\(L^2(\mu)\) function of \(a\), hence in \(L^2(\mu\times\nu)\), and
`harrisMatrix_memLp_product_iff` transfers this to \(L^2(\omega)\).

## Central character

`harrisMatrixProductAction_center`: let \(\eta\) be a character of the centre
of \(U\). If every central \(z_1\) of \(U_1\) acts on \(V\) by
\(\eta(\iota(z_1))\) (through `harrisMatrixDistinguishedCenterInclusion`) and
\(\tau(c)=\eta(c)\cdot 1\) for every \(c\in J\) central in \(U\), then every
central \(z\) of \(U\) acts on \(H\) by \(\eta(z)\). The proof writes
\(e^{-1}(z)=(a,c)\); \(a=\mathrm{pr}(z)\) is central in \(U_1\) because the
projection `harrisFactorProjection` is a homomorphism left inverse to \(\iota\),
then \(c=\iota(a)^{-1}z\) is central in \(U\) and
\(\eta(z)=\eta(\iota(a))\,\eta(c)\).

## Recovering the distinguished realization

`harrisMatrixProductDiagonal n R` is the bounded map \(V\to H^m\),
\(w\mapsto(\delta_j w)_j\), where \(\delta_j w\in H\) has \(w\) in coordinate
\(j\) and \(0\) elsewhere (`harrisMatrixProductDiagonal_apply`).
`harrisMatrixProductDiagonal_mem` shows that its image lies in the
\(\tau\)-multiplicity space `multiplicitySpace (harrisMatrixProductAction n d R τ) J τ`.
`harrisMatrixProductMultiplicity_eq_diagonal`: for irreducible \(\tau\), every
\(x\) in the multiplicity space equals the diagonal image of \(x_{ii}\), for any
\(i\). For \(y\in V\), the matrix \((\langle y,(x_j)_l\rangle)_{l,j}\) commutes
with all \(\tau(c)\), so it is scalar by Schur's lemma above.

`harrisMatrixProductMultiplicityEquiv n d R τ hm hτi` is the resulting bounded
linear isomorphism of \(V\) onto the multiplicity space, with inverse
\(x\mapsto x_{00}\). `harrisMatrixProductMultiplicityEquiv_action` says that it
intertwines \(R(a)\) with the action `multiplicityAction` of \(a\in U_1\) on the
multiplicity space. `harrisMatrixProductMultiplicity_nontrivial` gives that the
multiplicity space is nonzero, since \(V\) is (irreducibility of \(R\) includes
nontriviality).

`harrisMatrixProductMultiplicity_isEquivalent`: if \(\tau\) also has unitary
values, then for any proofs of unitarity of the product realization and of
nontriviality of its multiplicity space, the distinguished multiplicity
realization `harrisMatrixMultiplicityRepresentation` of the product realization
is boundedly equivalent to \(R\) (`HarrisMatrixRealRepresentation.IsEquivalent`).

`harrisMatrixProductAction_equivalent`: a bounded equivalence of distinguished
realizations \(R\cong R'\) gives a bounded equivalence of the product actions
with the same \(\tau\), coordinatewise.

## Statement

`HarrisMatrixProductRealizationStatement n d R τ dτ` (with `[Finite I]`) has
parameters \(R\), \(m\), \(\tau\colon J\to M_m(\mathbb C)\) and \(d\tau\). It
assumes \(m>0\), continuity of \(\tau\), irreducibility of \(\tau\), the tangent
and covariance hypotheses on \(d\tau\) of the realization above, and unitary
values of \(\tau\), and concludes:

1. for Haar measures \(\omega,\mu,\nu\) on \(U,U_1,J\), if \(R\) satisfies
   the discrete-series test for \(\mu\), the product realization satisfies it for
   \(\omega\);
2. for a character \(\eta\) of the centre of \(U\), if the centre of \(U_1\) acts
   on \(V\) through \(\eta\circ\iota\) and \(\tau(c)=\eta(c)\cdot1\) for
   \(c\in J\) central in \(U\), the centre of \(U\) acts on the product
   realization through \(\eta\);
3. if \(R\) preserves the inner product of \(V\), then the product realization
   preserves the inner product of \(H\), its \(\tau\)-multiplicity space is
   nonzero, and the resulting distinguished multiplicity realization is
   boundedly equivalent to \(R\).

`harrisMatrixProductRealization_statement` proves it from the results above.
The module does not treat the infinitesimal character of the product
realization.
