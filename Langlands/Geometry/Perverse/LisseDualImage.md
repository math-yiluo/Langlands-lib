# Arithmetic models for dual lisse realizations

The question here is whether a Weil dual admits an arithmetic model.
Consider an irreducible adic local system $G$ on a smooth irreducible
affine scheme $U$ over a finite field. Write $W$ for lisse Weil
realization and $R$ for realization of complexes.

`irreducibleDualModel` constructs a local system $H$ with
$W(H)\simeq W(G)^\vee$. Biduality makes the arithmetic sheaf dual of
$G$ nonzero. Choose an irreducible subsystem $H$ in that dual. The
tensor–Hom adjunction then gives at least two distinct pairings
$H\otimes G\to\mathbf 1$. Full faithfulness of realization on complexes
in degree zero transports this nontrivial Hom set to the Weil side.
The unit and tensor comparisons for geometric fibre pullback and the
Weil tensor–Hom adjunction give a nonzero map $i:W(H)\to W(G)^\vee$.

Both $W(G)$ and $W(H)$ are irreducible by `lisseRealization`. Following
the transpose argument of `WeilConjectures.WeilSheaf.DualIrreducible`,
the transpose $W(G)\to W(H)^\vee$ is also nonzero. The kernels are
lisse by closure under kernels on a locally Noetherian geometric fibre.
Thus both maps are monic. A nonzero cokernel of $i$ would give a
closed point with a strict stalk rank inequality contradicting the
opposite inequality from the transpose. Hence $i$ is invertible. This
argument uses no irreducibility assumption on the geometric fibre.

In pure relative dimension $d$, `irreducibleDualImage` applies smooth
Weil duality to identify the dual of $R(G)$ with $R(H)(d)[2d]$.
The comparison of the two orders of tensoring uses the common
description of the Tate twist as a constant Frobenius twist. Compatibility
of realization with Tate twists and shifts gives the arithmetic model.
