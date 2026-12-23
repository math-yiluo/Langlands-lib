# The volume calculations for induction of logarithmic coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.10, pp. 297–298, use coroots with **pairing one**. In the Euclidean
space of the split components, `IsNormalizedCoroot χ c` requires
$\chi(c)=1$ and $\langle c,x\rangle=\|c\|^2\chi(x)$ for every $x$.
This specifies the vector on the normal line to the root hyperplane.

`CorootVolumeStatement` gives the following three identities.

* For an unordered root set $B$, let $c_\alpha$ be vectors with
  $\chi_\alpha(c_\alpha)=1$ and $\rho_\alpha\in\mathbb R c_\alpha$.
  Equation (3) on p. 297 is
  $$
  m(B,\gamma)\operatorname{sgn}(B,\gamma)
  =\operatorname{vol}(c_B)\prod_{\alpha\in B}\chi_\alpha(\rho_\alpha).
  $$
  The left side is `basisWeight`. Each volume is the square root of the
  Gram determinant. Zero and negative scalar multiples are allowed.
* If $\psi$ restricts to $\chi$ on $U$, their normalized coroots $b,c$
  satisfy $\operatorname{pr}_U b=\chi(b)c$ and $\chi(b)>0$ when $c\in U$.
  This identifies the positive multiplier in the projection on p. 298.
* Let $B$ now be a lower set of roots $\beta$ restricting injectively to
  $\alpha=\mathrm{res}(\beta)$. Their normalized coroots $b_\beta$ form a
  basis of $\mathcal A_R^L$. The restricted normalized coroots $c_\alpha$
  lie in $U=\mathcal A_M^G$ and the evaluations agree on $U$. Under the
  indicated inclusions and the nonzero descent condition, the calculation
  $mm'_\beta=d_R^G(M,L)m_\beta$ on p. 298 reads
  $$
  \operatorname{vol}(c_{\mathrm{res}(B)})
  \prod_{\beta\in B}\chi_{\mathrm{res}(\beta)}(b_\beta)
  =d_R^G(M,L)\operatorname{vol}(b_B).
  $$
  `descentD` uses the same Euclidean measures as these Gram volumes.

The statement isolates the linear algebra for one lifting of roots. The
projection identity for the vectors attached to an induced orbit and the
sum over all liftings are separate from this calculation.
