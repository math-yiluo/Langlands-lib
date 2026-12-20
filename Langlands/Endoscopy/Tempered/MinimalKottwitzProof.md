# Deducing the two root-space identities

`Langlands.Endoscopy.Tempered.minimalKottwitz` combines the calculation of
AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), D.5, with
the change of quadratic forms in Lemma D.3.1. Under the specified Tate
values and $\Delta_s=\Delta_{\rm opp}$, the two numerical identities of
`WeilData.Kottwitz` reduce to the endoscopic identity alone. The proof
uses the same additive character and self-dual measure throughout.

`MatrixTrace.realizes` applies `splitTrace`, `evenTrace` or `unitaryTrace`
to the three possible presentations. `traceCartan` now computes the product
of the Fourier factor and the normalized nilpotent factor. Its hypothesis
on the Whittaker comparison follows by substituting the two specified Tate
products and $\Delta_s=\Delta_{\rm opp}$ in `D.whittaker`. This gives one
for the product.

The first comparison in the second part of `weilTransfer` expresses the
same product as

$$
\frac{\gamma(\psi\circ Q)}{\gamma(\psi\circ Q')}
\frac{\epsilon_T}{\epsilon_{T'}}.
$$

Substitute the endoscopic identity $\gamma(\psi\circ Q')=
\epsilon_S/\epsilon_{T'}$ and clear the nonzero epsilon factors to obtain
$\gamma(\psi\circ Q)=\epsilon_S/\epsilon_T$. This supplies the missing
conjunct. Conversely, the endoscopic identity is the second conjunct of
`D.Kottwitz`.

For the last implication `D.rescale'` gives the second-degree character
property of $\psi\circ Q'$ by `weilTransfer`. In `OppositeIsotropic.index`
the polar form has trivial radical. Indeed, a nonzero radical vector $x$
pairs trivially with every vector under the associated bicharacter.
Self-duality applied to the neighborhood $\{x\}^{\mathrm c}$ of zero then
places $x$ in its own complement. Vanishing of $Q'$ on each summand gives
vanishing of the polar form there. The half-diagonal of the polar form is
$Q'$, so `triangularWeil` with zero-dimensional toral part reduces its
index to the empty diagonal product, one by `diagonal_index`. The required
endoscopic identity now follows from $\epsilon_S=\epsilon_{T'}$.
