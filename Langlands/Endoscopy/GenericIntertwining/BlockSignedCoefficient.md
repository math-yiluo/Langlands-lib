# Local coefficients for the two transported GL integrals

The GL calculation in AGIKMS v3 §§1.7, 2.1–2.4 uses a pinned representative for each block permutation. For the inverse permutation this need not be the inverse representative. This module computes the effect on the local coefficient of returning to the original Levi. It uses `BlockModels.chamberCoefficient`, the GL chamber theorem, with its own pair factors. It requires neither a new comparison of local factors nor a choice of scalar for a Whittaker line.

Write $P$ for the standard parabolic and $Q$ for the Weyl pullback of the permuted standard parabolic. If $\Omega'_s$ is the Jacquet family for the permuted inducing functional, put $\Lambda_s=\Omega'_{ws}\circ A_s$, where `toPermuted` is the map $A_s$ given by left translation and the tensor permutation. Write $C_X(s)$ for `gammaProduct`, the product over the inversions of $w$ using the polynomials and epsilon data of $X$. Then `gamma_direct` gives

$$C_X(s)\Lambda_s(J_{Q|P}(s)f)=\Omega_s(f)$$

in a sufficiently positive chamber, given the forward chamber equation. Here $J_{Q|P}$ is `direct`. The forward translation and its inverse cancel in `toPermuted_direct`.

For the return let $c_i$ be the scalar action of $-1$ on the $i$th block. In a sufficiently positive chamber for $w^{-1}$ at $ws$, `gamma_opposite` proves

$$C_Y(ws)\Omega_s(J_{P|Q}(s)g)=
\left(\prod_{i<j,\, wj<wi} c_i^{n_j} c_j^{n_i}\right)\Lambda_s(g).$$

This result assumes irreducible tempered blocks and Jacquet families for the indicated nonzero inducing functional and its transport. The map $J_{P|Q}$ is `opposite`. `opposite_eval` cancels both reindexings and leaves evaluation at $\widetilde{w^{-1}}\widetilde w x$. The formula `inducedEval_weylProduct_mul` in `TitsSign` gives the displayed scalar. The twice permuted inducing functional equals the original one after identifying $w^{-1}w=1$. Uniqueness of Jacquet continuation identifies the final functional with the original family. `exists_chamber` supplies the auxiliary Jacquet family and its coefficient equation. The two inequalities on the parameters are separate and no intersection at a common $s$ is assumed.
