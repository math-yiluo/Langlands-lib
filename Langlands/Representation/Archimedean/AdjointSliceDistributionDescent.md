# Distribution descent in adjoint slice coordinates

For a smooth local chart of the form \(e(p,w)=\operatorname{Ad}(a(p))b(w)\), variation in \(p\) gives the infinitesimal adjoint field of the right-translated derivative of \(a\). The derivative formula follows by moving the curve of conjugators to the identity using \(a(p)^{-1}\) and differentiating the adjoint representation there.

`IsInvariantUnderLinearFields` means that a distribution on an open subset of a finite-dimensional real normed space annihilates the divergence-corrected derivatives of the specified linear fields. Take these fields to be the infinitesimal adjoint action and the open subset to contain the chart target. Jacobian-normalized chart transport and the smooth coefficients of the right-translated derivative in a basis give vanishing of every constant orbit derivative of the normalized distribution. If the orbit parameter varies over a linear image of an open coordinate box, pulling back to that box gives a factorization through its Lebesgue integral. Inserting a fixed orbit test of integral one defines the distribution on the slice.

For an affine slice in a semisimple centralizer, these calculations give the distribution factorization used in Wallach, *Real Reductive Groups I*, §8.3.12. The factorization uses only the displayed adjoint chart and infinitesimal invariance.
