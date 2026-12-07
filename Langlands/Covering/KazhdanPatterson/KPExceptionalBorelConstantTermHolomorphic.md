# The Borel constant term of a holomorphically continued normalized family

Kazhdan–Patterson, *Metaplectic forms* (Publ. Math. IHÉS 59, 1984),
§II.1, p. 114, state that by Proposition II.1.2 the constant term along
the Borel subgroup of the residue \(\theta(\cdot, \omega, f_0)\) at an
exceptional point \(\omega\) is \(\tilde I_{w_0}(f_0, \omega)\), the
limit as \(\omega' \to \omega\) of
\(\bigl(\prod_{\alpha > 0} L((\omega')_\alpha^n)\bigr)^{-1}
I_{w_0}(f_0, \omega')\). `KPExceptionalBorelConstantTermLimit` proves the
limit argument behind this statement when the normalized Eisenstein
family converges locally uniformly. This module proves the same identity
under a different analytic hypothesis: near \(0\), the normalized family
agrees with a holomorphic family of continuous functions, with
holomorphy in the weak sense `Langlands.Analysis.Meromorphic.IsHolomorphicOn`
(Bernstein–Lapid §3.1) for the compact-open topology on
\(C(E, \mathbb{C})\). The conclusion concerns the value of that family
at \(0\), which takes the place of the residue. No uniformity in the
point \(g\) is assumed. All analytic inputs
are hypotheses.

## The statement

`KPExceptionalBorelConstantTermHolomorphic U l μ` fixes a lift family
`U`, a homomorphism `l` from the adelic upper unitriangular group to the
cover \(E\), and a measure `μ` on \(\mathbb{A}_K\). The number field
\(K\) has compact additive adelic quotient and the cover has continuous
multiplication. It assumes the hypotheses of
`BorelConstantTermHolomorphicLimit`: `μ` is a covolume-one additive Haar
measure, and `l` is a continuous compatible Borel lift that agrees with
the rational splitting on the rational upper unitriangular matrices.
Write \(N(\nu) = \bigl(\prod_{q} \Lambda_q(\nu)\bigr)^{-1}\), the product
over the positive roots \(q = (i, j)\), \(i < j\). The data are a filter
\(L\) on \(\mathbb{C}^r\) that is nontrivial and finer than the
neighbourhood filter of \(0\), functions \(\mathrm{Eis}_\nu\) on the
cover, a family \(\Phi : \mathbb{C}^r \to C(E, \mathbb{C})\), a set
\(W \subseteq \mathbb{C}^r\), a point \(g\), ideles
\(t_1, \dots, t_r\), and scalars \(\mathrm{Iw}(\nu)\) and \(\tilde I\).
The hypotheses are:

* \(W\) is a neighbourhood of \(0\), and \(\Phi\) is weakly holomorphic
  on \(W\): for every continuous linear form \(\lambda\) on
  \(C(E, \mathbb{C})\) with the compact-open topology,
  \(\nu \mapsto \lambda(\Phi(\nu))\) is complex differentiable on \(W\);
* for \(\nu \in W\), \(\Phi(\nu)\) is left invariant under `l` of the
  rational upper unitriangular matrices;
* eventually along \(L\), \(N(\nu)\,\mathrm{Eis}_\nu(x) = \Phi(\nu)(x)\)
  for all \(x \in E\);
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

The conclusion is \(\operatorname{borelConstantTerm} U\, \Phi(0)\, (g) =
\tilde I\).

In the setting of Kazhdan and Patterson, \(\Lambda_{(i,j)}(\nu)\) is the
completed L-function of the root character \((i, j)\) at
\(n(\nu_i - \nu_j)\), as in `IsKPExceptionalResidue`, and
\(\mathrm{Iw}(\nu)\) is the continued long intertwining integral divided
by the height character, as in `KPExceptionalGlobalKernelProperties`.
The family \(\Phi\) is the form in which an analytic continuation of the
normalized Eisenstein series with values in a space of continuous
functions, mapping continuously to \(C(E, \mathbb{C})\), would provide
the residue. This module derives none of these hypotheses.

## Proof

`kpExceptionalBorelConstantTermHolomorphic` proves the statement. By
`borelConstantTerm_holomorphicLimit`, applied to \(\Phi\) on \(W\) and
to the functions \(N(\nu)\,\mathrm{Eis}_\nu\), which agree with
\(\Phi(\nu)\) eventually along \(L\), the Borel constant term of
\(N(\nu)\,\mathrm{Eis}_\nu\) at \(g\) tends to that of \(\Phi(0)\). With
`borelConstantTerm_const_mul` this says that
\(N(\nu)\operatorname{borelConstantTerm} U\, \mathrm{Eis}_\nu (g)\)
tends to \(\operatorname{borelConstantTerm} U\, \Phi(0)\, (g)\). The
rest follows the proof of `kpExceptionalBorelConstantTermLimit`. By the
eventual Weyl expansion and `kpExceptionalWeylSumLimit`, the same
values tend to \(\beta_{w_0}\), and \(N(\nu) M_{w_0}(\nu)\) tends to
\(\beta_{w_0}\). The height character is continuous by
`differentiable_borelHeightCharacter` and equals \(1\) at \(0\), so
\(N(\nu) M_{w_0}(\nu)\) also tends to \(\tilde I\). Limits along the
nontrivial filter \(L\) are unique, so
\(\operatorname{borelConstantTerm} U\, \Phi(0)\, (g) = \beta_{w_0} =
\tilde I\).
