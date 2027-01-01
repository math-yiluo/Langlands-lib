# Opposite block heights for unitary and even orthogonal Levi subgroups

`ClassicalOppositeHeightsStatement` concerns the actual determinant orders of the diagonal blocks in three p-adic matrix models. For any Levi element $m$ and matrix coordinate $x$, write $j(x)$ for the block of the cut label containing $x$. The conclusion is

$$
 H(m)_{j(x^{\mathrm{rev}})}=-H(m)_{j(x)}.
$$

In the quasi-split unitary group the blocks are defined over the quadratic extension and the normalized order is the order in that field. In the even special orthogonal group use the basis and cells of the chosen standard flag. In the full even orthogonal group use the basis and cells of `stableFlag` and any witness of `FullParabolicStatement`. The assertion applies to every flag in these models. In particular the height on a self-paired block vanishes.

This is a derived matrix identity used to control twist coordinates for the common-Levi operators in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, v3, §1.7 and §A.6, Proposition 1.7.2. The form pairs opposite blocks by inverse transpose, with field conjugation for unitary groups. Determinant orders turn the inverse into negation and are invariant under that conjugation. For a single cut the pairing with a twist consequently depends only on the difference of the two outer parameters. For several cuts this statement gives the relations within each opposite pair, leaving the relations between distinct pairs to separate arguments.
