# The Borel constant term of a normalized limit at an exceptional point

Kazhdan–Patterson, *Metaplectic forms* (Publ. Math. IHÉS 59, 1984),
§II.1, p. 114, state that by Proposition II.1.2 the constant term along
the Borel subgroup of the residue \(\theta(\cdot, \omega, f_0)\) at an
exceptional point \(\omega\) is \(\tilde I_{w_0}(f_0, \omega)\), the
limit as \(\omega' \to \omega\) of
\(\bigl(\prod_{\alpha > 0} L((\omega')_\alpha^n)\bigr)^{-1}
I_{w_0}(f_0, \omega')\). This module proves the limit argument behind
that statement. The analytic inputs are hypotheses.

## The constant multiple

`borelConstantTerm_const_mul` proves
\(\operatorname{borelConstantTerm} U (c\varphi) =
c \operatorname{borelConstantTerm} U \varphi\) for every constant
\(c \in \mathbb{C}\) and every function \(\varphi\). Each step of
`borelConstantTerm` is a Bochner integral (`blockUnipotentAverage`),
and `integral_const_mul` moves the constant out of it with no
integrability hypothesis. Induction along the list of block shapes
then gives the identity.

## The limit statement

`KPExceptionalBorelConstantTermLimit U l μ` fixes a lift family `U`, a
homomorphism `l` from the adelic upper unitriangular group to the
cover, and a measure `μ` on \(\mathbb{A}_K\). It assumes the
hypotheses of `BorelConstantTermPreservesLocallyUniformLimits`: `μ` is
a covolume-one additive Haar measure, and `l` is a continuous
compatible Borel lift that agrees with the rational splitting on the
rational upper unitriangular matrices. Write
\(N(\nu) = \bigl(\prod_{q} \Lambda_q(\nu)\bigr)^{-1}\), the product
over the positive roots \(q = (i, j)\), \(i < j\). The data are a filter
\(L\) on \(\mathbb{C}^r\) that is nontrivial and finer than the
neighbourhood filter of \(0\), functions \(\mathrm{Eis}_\nu\) and
\(\theta\) on the cover, a point \(g\), ideles \(t_1, \dots, t_r\), and
scalars \(\mathrm{Iw}(\nu)\) and \(\tilde I\). The hypotheses are:

* eventually along \(L\), \(\mathrm{Eis}_\nu\) is continuous and left
  invariant under `l` of the rational upper unitriangular matrices;
* \(\theta\) is continuous and has the same left invariance;
* \(N(\nu)\,\mathrm{Eis}_\nu\) converges locally uniformly to
  \(\theta\) along \(L\);
* \(N(\nu)\,\mathrm{Iw}(\nu)\) tends to \(\tilde I\) along \(L\);
* the hypotheses of `KPExceptionalWeylSumLimit` for root factors
  \(\Lambda_q(\nu)\), terms \(M_w(\nu)\) and regular factors
  \(H_w(\nu)\) along \(L\): the reciprocals \(\Lambda_q(\nu)^{-1}\) have
  limits that vanish on the simple roots, each \(H_w\) has a limit
  \(\beta_w\), the root factors are eventually nonzero, and eventually
  \(M_w(\nu) = \prod_{q \in \operatorname{Inv}(w^{-1})} \Lambda_q(\nu)
  \cdot H_w(\nu)\) for every permutation \(w\);
* eventually the Borel constant term of \(\mathrm{Eis}_\nu\) at \(g\)
  is the Weyl sum \(\sum_w M_w(\nu)\), and the term of the longest
  permutation \(w_0\) (`Fin.revPerm`) is
  \(\prod_i \lVert t_i \rVert^{\nu_{w_0(i)}} \cdot \mathrm{Iw}(\nu)\)
  (`borelHeightCharacter`).

The conclusion is \(\operatorname{borelConstantTerm} U \theta (g) =
\tilde I\).

In the setting of Kazhdan and Patterson, \(\Lambda_{(i,j)}(\nu)\) is the
completed L-function of the root character \((i, j)\) at
\(n(\nu_i - \nu_j)\), as in `IsKPExceptionalResidue`. The expansion is the constant-term
formula of Proposition II.1.2, continued to the parameters along
\(L\), and
\(\mathrm{Iw}(\nu)\) is the continued long intertwining integral
divided by the height character, as in
`KPExceptionalGlobalKernelProperties`. This module derives none of
these hypotheses. In particular, the residue property
`IsKPExceptionalResidue` asserts pointwise convergence only, while the
statement here assumes locally uniform convergence.

## Proof

`kpExceptionalBorelConstantTermLimit` proves the statement.
`tendsto_borelConstantTerm_of_tendstoLocallyUniformly` applies to the
normalized functions \(N(\nu)\,\mathrm{Eis}_\nu\), which inherit
continuity and rational invariance. With
`borelConstantTerm_const_mul` it shows that
\(N(\nu)\operatorname{borelConstantTerm} U\, \mathrm{Eis}_\nu (g)\)
tends to \(\operatorname{borelConstantTerm} U \theta (g)\). By the
eventual Weyl expansion and `kpExceptionalWeylSumLimit`, the same
values tend to \(\beta_{w_0}\), and \(N(\nu) M_{w_0}(\nu)\) tends to
\(\beta_{w_0}\).

The height character \(\nu \mapsto \prod_i \lVert t_i
\rVert^{\nu_{w_0(i)}}\) is continuous by
`differentiable_borelHeightCharacter` and equals \(1\) at \(\nu = 0\).
It therefore tends to \(1\) along \(L\). Since \(N(\nu) M_{w_0}(\nu)\)
is eventually this height times \(N(\nu)\,\mathrm{Iw}(\nu)\), it also
tends to \(\tilde I\). Limits along the nontrivial filter \(L\) are
unique, so \(\operatorname{borelConstantTerm} U \theta (g) =
\beta_{w_0} = \tilde I\).
