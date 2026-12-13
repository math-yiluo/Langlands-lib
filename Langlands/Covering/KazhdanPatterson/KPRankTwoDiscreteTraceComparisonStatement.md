# Discrete trace comparison with prescribed outside components

`Langlands.KazhdanPatterson.KPRankTwoDiscreteTraceComparisonStatement` is a
derived spectral input for strong multiplicity one. This file states it.

## The family being counted

Use the number field, compactness of the additive adelic quotient,
primitive root of unity, Steinberg and torus hypotheses, integral levels,
splittings, Hilbert symbol normalization and local topologies of
`KPRankTwoStrongMultiplicityOneStatement`. Thus the rank is two, the twist
is zero and the degree $n$ can be even. Use a faithful kernel character
$\varepsilon$ and a finite nonzero right invariant measure on the quotient
by the lifted split centre and the rational points. Fix a continuous
character $\chi$ of the centre of the adelic cover, trivial on its
intersection with the automorphic subgroup. Let $V$ be a genuine discrete
subspace of this quotient $L^2$ on which the centre acts through $\chi$.

At a finite place $v$, `common v X` means that $V$ and $X$ are both
isotypic for one irreducible admissible representation of the twisted
local model. Its splitting topology must agree with the topology of the
adelic factor via the specified equivalence. Isotypicity uses a nonzero
intertwiner and density of the sum of intertwiner images as in
`IsKPL2RightTranslationIsotypic`.

Given a finite set $T$ of finite places with `common v V` for $v$ outside
$T$, there exists a finite set $S\supseteq T$ of finite places with the
following property. Form the set of all genuine discrete subspaces $X$
with central character $\chi$ and `common v X` outside $S$. Take any
pairwise orthogonal subset $A$ of this set containing $V$ whose closed
sum contains every such $X$. Each member of $A$ counts separately, even
if two are equivalent as representations. The closed sum condition allows
for irreducible subspaces embedded diagonally in several copies.

## The trace identity

At each $v\in S$ there are compatible local splitting data and a Haar
measure on the twisted cover. Each $i\in A$ has an irreducible admissible
local component $\pi_{iv}$ there, again in the sense of isotypicity.
For all tuples of Schwartz–Bruhat tests the sum
$$
  \sum_{i\in A}\prod_{v\in S}\Theta_{\pi_{iv}}(f_v)
$$
converges over finite subsets of $A$. `HasSimpleProductTrace` says that
it is identically zero or that there is a tuple of irreducible admissible
representations $\tau_v$ for which it equals
$\prod_{v\in S}\Theta_{\tau_v}(f_v)$ for every tuple of tests. Both sides
use the same local measures. No global lift is supplied or assumed.

## Origin and scope

Flicker, *Automorphic forms on covering groups of GL(2)*, §4.3, pp. 170–171,
formula (1) and the concluding discussion, fixes unramified components
outside a finite set and obtains at most one term on the linear side.
The proof in §5.3, p. 180, starts from a genuine discrete constituent and
rewrites the linear term as a product of local traces before using linear
independence. The sum includes both the cuspidal and residual spectra.
The alternative of a zero sum here leaves nonvanishing to the argument
with product characters. See also the sign discussion on p. 181 for the
even degree case. Source `flicker-1980-covering-groups-gl2`, SHA-256
`ae4892286494572ea18a512b802c66f7d83af68c1e3dd603d7283e6e63a35d3b`.

The finite-place identity is an internal formulation. A derivation must
identify the Hilbert decomposition with the source spectrum and the
outside isotypicity with the unramified data after enlarging $T$. It must
also justify local transfer, central averaging and removal of the infinite
factors with unit coefficients. In particular §4.3 imposes an orbital
condition at an archimedean place. Flicker–Kazhdan, *Metaplectic
correspondence*, p. 109, discusses the comparison for arbitrary tests in
rank two and corrections to the earlier argument at parameter zero. Those
remarks alone do not supply the finite-place normalization.
Source `flicker-kazhdan-1986-metaplectic-correspondence`, SHA-256
`483c6fb2042bf9bb85348d7442a70ec99ab7d1e197a63b500a599785179c3144`.
