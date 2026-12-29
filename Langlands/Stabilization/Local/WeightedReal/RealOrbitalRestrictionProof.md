# Comparing the measures on one real twisted orbit

`realOrbitalRestriction` proves `RealOrbitalRestrictionStatement`.
Write $S$ for the orbit of $p$ and $\eta$ for the image of the given
Weil measure on $H\backslash M(\mathbb R)$. Here $H$ consists of the
real points of the algebraic identity component in the full twisted
centralizer $J$. The proof uses the finiteness of $H\backslash J$
from `schemeCentralizer`.

For a compact set $K$ in the group, the preimage in the quotient of the
orbit image of $K$ is contained in the union of the images of $aK$ for
representatives $a$ of $H\backslash J$. This finite union is compact.
A countable compact covering of the group therefore gives a cover of
$S$ by sets of finite $\eta$-measure. The complement of $S$ is null.
This proves $\sigma$-finiteness even if $S$ has a boundary in its
closure. Right translation on the quotient gives twisted invariance.

Suppose that $\mu$ is invariant, finite on compact sets and gives $S$
positive mass. For a $\mu$-null Borel set $N$, Fubini gives a point of
$S$ whose translates avoid $N$ for Haar-almost every group element.
Left invariance of Haar measure gives this property at every point of
$S$. Fubini for $\eta$ and its invariance now give $\eta(N)=0$.

The derivative $d\eta/d\mu$ is almost everywhere invariant under each
fixed translation by `MeasurableEmbedding.rnDeriv_map`. Fubini again
gives a full measure set of points where this equality holds for
Haar-almost every translation. Any two such points on $S$ have equal
derivative, by translating one of the two Haar-full sets before taking
their intersection. One can choose a point there with finite derivative
since $\eta$ is $\sigma$-finite and $\mu(S)>0$. Restrict the density
formula to $S$ and use that $\eta$ is carried by $S$. Its nonvanishing
forces the constant to be positive. The resulting scalar multiple of
$\mu|_S$ is finite on compact sets.
