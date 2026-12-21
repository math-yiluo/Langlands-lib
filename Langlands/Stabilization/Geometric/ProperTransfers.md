# Proper terms of the geometric recursion

The indexing and transfer inputs here follow James Arthur, *A stable trace
formula I. General expansions*, §4, pp. 61–65, §5, pp. 74–75 and 77–78,
and §7, pp. 90–97, especially Lemma 7.1 and (7.1)–(7.6).

For a source basis at $V$, `ProperTransfers` organizes the input to the
sum over $\mathcal E_{\rm ell}^{0}(G,V)$. In the quasi-split case the
distinguished term of coefficient one is handled separately. The list
`EllipticRepresentatives` is finite, with elliptic, pairwise inequivalent
`GlobalStandardEndoscopicDatum` representatives over common localization
maps. This uses the ordinary global datum of `Endoscopy.Data.Localization`,
whose cocycle becomes a coboundary at each place. No global coboundary is
required.

For each representative `AuxiliaryTransfer` records a quasi-split base
and a quasi-split auxiliary $K$-group $H$ with a global central extension
onto the base. It includes the central torus and character for the auxiliary
tests, their distribution bases, the rational weight $\iota(G,G')$, a
relation between source and auxiliary tests and an optional image in
$\Delta^{\mathcal E}$ for each **stable** auxiliary index. A missing image
means the pair is irrelevant. `Pair` keeps the representative and stable
index together. `Fibre` retains every such pair mapping to an index in a
specified semisimple part, including distinct pairs with the same image.
These parts serve only to group coordinates. Finer stable classes can be
kept within a part.

The induction bound `Smaller` compares the Lie dimensions of the actual
derived subgroups for every pair of components. At equal dimension the
source must be non-quasi-split and the auxiliary group quasi-split.
`innerAtEquality` then requires the base to contain a component isomorphic
to a quasi-split inner form of the source, with the twist specified globally
and locally. The comparison uses the derived dimension so that a central
torus in the auxiliary extension does not count toward it.

`Matches` is a separate hypothesis. It asks for matching tests in general
and on the admissible subspace. On all matches each stable auxiliary basis
vector evaluates as its image on the source, or as zero for irrelevant
pairs. Thus the relation can allow many representatives of the same
transferred test in the stable quotient.

This interface records choices. Its application to Arthur's sum requires
the realization of the dual data on the given groups, the complete list
of proper relevant classes unramified outside $V$, compatible auxiliary
embeddings and characters as in Lemma 7.1, and the identification of the
weights and matching relation with the normalized ones for those choices.
Neither existence of those choices nor a coefficient comparison follows
from the indexing data alone.
