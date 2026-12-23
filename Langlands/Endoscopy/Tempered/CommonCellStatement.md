# Invariance on the full Whittaker space of a signed induction

`CommonCellStatement` treats the ordinary equation of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 1.8.1(1), p. 27, in the generic action of
Appendix D.2, pp. 181–182. The signed data use the transfer identity of
§1.10, p. 30, and the comparison on products in Lemma 6.3.1, pp. 106–107.
The multiplicity issue comes from §2.1, pp. 34–35. In particular,
Lemma 2.1.1(b) permits two independent Whittaker functionals on a full
even orthogonal representation whose connected restriction is reducible.
In such a case the parabolic can meet the other component. The two
functionals can arise from the Levi itself.

Fix a nonarchimedean signed table place, its `SignedSource` and $(U,\chi)$.
`CommonCell` assumes full-group Bruhat heredity geometry and smoothness
of the inflated inducing representations, and finite-dimensional spaces
of residual Whittaker functionals. There is no prescribed dimension or
count of generic occurrences. Each class with nonzero induced functional
space has a generic realization with the residual shift of the prescribed
lift and the following `CellEquations`.

* The inflated inducing representation on this model is smooth, the
  parabolic and integration domain are closed, the open cell map is an
  open embedding and the restricted character has open kernel.
* For each nonzero inducing functional $\omega$, assume the ordinary
  equation $\Lambda_w\circ T=\Lambda$, with $T$ the normalized operator
  on the chosen realization. The two functionals are values of continued
  Jacquet integrals with inducing functional $\omega$. For a given class
  the same Jacquet cell, including its measure, works for all $\omega$ on
  both sides. The compact models and continuation lines can vary.

Then for every inducing class $c$, every $(U,\chi)$-functional $\ell$
on the full normalized induction and every section $y$,

$$\ell(R_{\mathrm{self},c}\,y)=\ell(y).$$

Here `R.selfMap` incorporates the paired extension. The content beyond
the assumed ordinary equation is the compatibility of that extension
and the passage from continued integrals to **all** functionals. Testing
a basis on one small set permits this passage even when two independent
functionals occur on the same cell. The statement concerns the full
heredity case. The decomposition into two translates of a connected
induction and the exceptional equation with left translation are separate
cases.
