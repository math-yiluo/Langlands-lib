# Rational labels for elliptic unipotent orbits

For a global $K$-group $G$ and a finite set $S$ of places containing
the infinite places, `G.rationalUnipotentLabels S` records a component
$i$ and a conjugacy class in the full product of the corresponding
local groups. The class must contain the image of a rational unipotent
element of that component.

`UnipotentLabelEquivalenceStatement` first asserts that every such
rational element defines a `RationalOrbit` with semisimple part one
and unipotent orbital label. Assume further that levels hyperspecial
outside $S$ are given in every component. For the distribution basis
$D$ the statement gives an equivalence
$$
D.\Gamma_{\mathrm{ell,unip}}\;\simeq\;G.\mathrm{rationalUnipotentLabels}(S).
$$
Every index on the left has a rational representative with semisimple
part one. For **any** rational representative $x=su$ of that index, its
image under the equivalence is the component of $x$ together with the
full local conjugacy class of $u$.

This compares the indexing by rational unipotent elements up to
conjugacy at $S$ in J. Arthur, *A measure on the unipotent variety*,
Theorem 8.1, p. 1269 and the number field extension on p. 1273, with
the elliptic orbital indexing in *A stable trace formula I. General
expansions*, §2, pp. 26–29, (2.4) and (2.6). It is a derived comparison
of indices. It requires no finiteness assumption on either index set
and makes no assertion about the normalization of the orbital measures.
