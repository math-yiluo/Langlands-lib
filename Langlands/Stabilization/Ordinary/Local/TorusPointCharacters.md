# Algebraic characters on torus points over a splitting field

`TorusPointCharactersStatement` gives the character interpretation of
integral linear forms used to test regularity and continuity in the
three-place argument of Arthur, *A stable trace formula III*, §8,
Lemma 8.1, pp. 118–124. This is a derived comparison for the tensor
description of a torus.

Let $T$ be an affine commutative group scheme over $F$ split as a torus
by $E/F$. For $S=T_E$, `latticeForm` sends a character $\chi$ of $S$
to the integral linear form $\nu\mapsto\langle\chi,\nu\rangle$ on
$X_*(S)$, with the lifted integers used as scalars. This is a bijection
by perfectness of the pairing on a split torus.

For $L$ in a tower $F\subset E\subset L$, `splitCharacter` evaluates
$\chi$ on $T(L)$ via the canonical identification with $S(L)$. Assume
that $L$ has a topology making it a topological ring. Then the affine
point topology on $T(L)$ is induced by the map
$$
y\longmapsto(\chi(y))_{\chi\in X^*(S)}\in\prod_{\chi\in X^*(S)}L^\times.
$$
Each coordinate is continuous by functoriality. A basis of characters
already recovers the split point coordinates. Moreover, on a pure tensor
$x\otimes\nu$ evaluated by `towerEvaluation`, this character has value
$x^{\langle\chi,\nu\rangle}$ because the endomorphism $\chi\circ\nu$
of the multiplicative group is that power map.

The characters here are all algebraic characters over $E$. No choice of
a root system is required for this comparison.
