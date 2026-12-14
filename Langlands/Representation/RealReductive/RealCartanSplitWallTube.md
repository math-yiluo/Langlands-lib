# A regular tube extending along the whole split ray

Fix a theta-stable Cartan, a real root triple with coroot $H$, and a compact
base point $b$ on its rank-one wall. Suppose the zero group is the whole group.
Write $Z$ for the kernel of the real part of the root $\alpha$.
`splitWallTube` is the image of $B_Z(0,r)\times(0,\infty)$ under the linear
chart $(z,t)\mapsto z+tH$. This is an open, preconnected set.

`exists_regular_splitWallTube` gives a positive radius for which
$b\exp(z+tH)$ is regular throughout the tube. By
[CartanSliceNormalizedNumerator](CartanSliceNormalizedNumerator.md), a
singularity would require a negative letter $\beta$ with
$\exp(\beta(z+tH))=\chi_\beta(b)^{-1}$. The right side has norm one by
compactness. Thus the real part of $\beta(z+tH)$ would vanish.

* For $\chi_\beta(b)=1$, the wall hypothesis gives $\beta=\pm\alpha$.
  The real part is then $\pm2t$, which is nonzero.
* Otherwise the phase alone excludes equality for small $z$. The value
  $\beta(H)$ is real because $H$ is in the split part, so the phase is
  $\exp(i\operatorname{Im}\beta(z))$, independent of $t$. It is continuous
  and equals one at the origin.

Intersect the finitely many neighborhoods in $Z$ and take a ball inside the
intersection. In particular there is no upper bound on the positive normal
parameter in this argument.

For an inner-type group and a function whose regular germs satisfy the
specified central equations with free Weyl orbit, `exists_splitWallExpansion`
applies [CartanSliceTraceExpansion](CartanSliceTraceExpansion.md) on this
single tube. Uniqueness of the eigenvalues on the nonzero basis vectors
identifies the resulting denominator with `splitWallDenominator`. The same
coefficients work for all positive $t$ and all $z$ in a neighborhood of zero.
