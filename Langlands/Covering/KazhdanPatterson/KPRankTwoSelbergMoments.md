# The automorphic mixed moments for rank two

`KPRankTwoSelbergMomentsStatement` formulates a sufficient input for
[the spherical comparison](KPRankTwoSelbergComparison.md). The model is
Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, §§4.0–4.2,
pp. 163–168, especially §4.1 (2) and §4.2 Lemmas 1 and 2 (source
`flicker-1980-covering-groups-gl2`, SHA-256
`ae4892286494572ea18a512b802c66f7d83af68c1e3dd603d7283e6e63a35d3b`).
The formulation is internal. It retains the discrete difference and the
continuous terms before spherical isolation, using only mixed moments of
unramified parameters. It does not assert that the hypotheses of Flicker's
comparison are automatic in the Library setting.

## Global input

Fix the even-degree, twist-zero adelic data and faithful coefficient
character of `KPRankTwoSelbergComparisonStatement`, with the same models of
the completions, local topologies and nonzero finite right-invariant measure
on the quotient by the rational lift and lifted split centre. Take a
cuspidal realization $S$ trivial on the split centre and spherical at
infinity, and any attached system $t$. Here each finite component has an
**irreducible** metic witness. For all sufficiently large finite sets $V$
containing the exceptional set of $t$, supply compatible local split data,
irreducible admissible ordinary components and covering Haar measures at
$V$. The assertion supplies ordinary Haar measures and genuine discrete
subspaces $X_i$ of the given quotient $L^2$. Every family of irreducible
admissible covering components isotypic in these subspaces at $V$ must
satisfy `KPRankTwoSelbergMoments`.

Outside $V$, write $z_{kw}$ for the pairs of nonzero complex parameters
indexed by $I\sqcup J$ and $y_w$ for the distinguished pair. The unordered
$y_w$ is the eigenvalue multiset of $t$. Each $z_{iw}$ on the covering side
satisfies `KPOutsidePrincipalEmbedding` for $X_i$. In particular these are
the uniformizer values of the power parameters of an induction containing
an irreducible isotypic model. For each auxiliary $j$, the Euler factors
agree almost everywhere with the product from a list of cuspidal blocks
whose multiset differs from the singleton of $S$. On both families of
$z_{kw}$, the sum $u$ and product $d$ satisfy $|d|=1$, $d\bar u=u$ and a
bound $|u|\le R_w$ independent of $k$.

For tests $(f,\tilde f)$ at $V$ require anti-genuineness of the covering
functions and the orbital identity with `kpTwistedStarMap` whenever the
$n$th power is regular semisimple. Write $p_i(\tilde f)$ and $q(f)$ for
the respective products of covering and ordinary distribution characters.
There must be coefficients $a_i$ and $b\ne0$ independent of the tests.
For each matching pair the assertion requires signed auxiliary coefficients
$c_j$ such that [LineMoments](KPRankTwoSelbergLines.md) holds with discrete
coefficients $a_i p_i(\tilde f)$ and $c_j$, and distinguished weight $b q(f)$.
Thus the difference tested on every product of nonnegative powers of $u_w$
and integral powers of $d_w$ is a sum of integrals over unitary induction
lines with summable $L^1$ norms of the densities. The line data are common
to all these products for the given matching pair.

The intended $b$ includes the detecting trace at infinity and the ordinary
normalization. A trace formula derivation must secure its nonvanishing with
the required singular orbit restrictions, including for nonsplit real covers.
It must compare the central and star conventions, account for the discrete
residues as well as cusp forms and justify the support of any auxiliary
terms from the ordinary spectrum or proper Levi subgroups. The formula
allows signed auxiliary terms and does not specify their individual origins.
No finite supercuspidal place is assumed.

## Deduction of the spherical comparison

`kpRankTwoSelbergComparison_of_moments` takes this global input as a
hypothesis. It uses `kpRankTwoMeticComponentRefinement` at each finite
place and enlarges the initial finite set by the exceptional set of $t$.
It keeps the measures and subspaces and applies
`KPRankTwoSelbergMoments.comparison` to each supplied family of local
covering models.

There is a finite place outside $V$ by `numberField_finitePlaces_infinite`.
Use the full spherical Hecke algebra at each `CompletionPadic.padicField`,
with $q_w^{-1/2}T_1$ and $T_2$ as the marked elements. `eval_U` and `eval_D`
give the sum and product of the pair. `eval_star` gives adjoint compatibility
on the $z_{kw}$, and `kpUnitarySatakeParameter_of_splitCentre` followed by
`KPUnitarySatakeParameter.bound_star` gives it for $y_w$. The bound `radius`
controls both the discrete and continuous terms. Each block product yields
an attached isobaric system via `KPIsobaricBlockProduct.isobaric`. Finally
`LineMoments.insertions` keeps the discrete coefficients, absorbs the
initial spherical tensor into the line densities and gives the identity
for every additional test at the chosen place. The proof does not establish
the automorphic mixed moments themselves.
