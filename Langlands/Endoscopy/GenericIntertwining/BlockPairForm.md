# Contracting a product of Whittaker forms at an adjacent pair

The maximal-step reduction in AGIKMS v3, §§2.1–2.3, uses induction in stages to reduce comparisons to a pair of blocks. The following tensor calculation gives the Whittaker form used on a pair in that argument for general linear groups.

`BlockLine.ProductWhittakerForm ψ ω` means that some scalar $c$ and block Whittaker forms $\ell_i$ for the entrywise character of $\psi$ satisfy
\[
  \omega(\mathop{\otimes}_i v_i)=c\prod_i\ell_i(v_i).
\]
This condition allows zero. It imposes no irreducibility or growth condition on the blocks.

For adjacent $i,j$ and nonzero $\omega$ satisfying this condition, `ProductWhittakerForm.pair` gives a single nonzero Whittaker form $\eta$ for the ordered two-block Levi. For each unramified parameter $s$ there is a functional $\alpha$ on the outside factors such that
\[
 \omega(x)=\eta(\operatorname{adjacentPairSliceValue}(B,h_{ij},\pi,s,\alpha,x)).
\]
In particular $\eta$ is independent of $s$.

On pure tensors, the action at parameter zero is the external tensor action because every determinant power at zero is trivial. Thus the product functional transforms by the product character. Transport this calculation along equality of block shapes to obtain $\eta$ on the ordered pair. Use $c$ times the product on the remaining groups of slots for the outside functional, transported to each $s$ by `adjacentOutsideDualAt`. Regroup the original finite product by `adjacentBlockEquiv`, then split off the merged index. This proves the equality on pure tensors, and linearity extends it to every tensor. If $\eta$ vanished, the equality at $s=0$ would force $\omega=0$.
