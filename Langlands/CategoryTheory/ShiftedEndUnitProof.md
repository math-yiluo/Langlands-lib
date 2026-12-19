# Centrality of endomorphisms of the tensor unit

`Langlands.CategoryTheory.shiftedEndUnit` proves `ShiftedEndUnitStatement`,
stated in `Langlands.CategoryTheory.ShiftedEndUnit`. The proof uses the
multiplication and functoriality formulas of `Langlands.CategoryTheory.ShiftedEndProof`.

Write $\iota_i$ for the inclusion of the degree $i$ summand of the ring
$E(X)$ of shifted endomorphisms, and recall that
$\iota_i(f)\,\iota_j(g)=\iota_{i+j}(g\text{ followed by }f[j])$, that is,
`g.comp f` in Mathlib's notation. The class of $s\in\operatorname{End}(X)$
is $\iota_0(s)$, where $s$ is read in degree zero through `ShiftedHom.mk₀`.

## Multiplication by a degree-zero class

`ShiftedEnd.incl_mul_comp` restates `ShiftedEnd.incl_mul` with the degree of
the product given by any equality $i+j=k$; it is proved by substituting $k$.
Applied with $i+0=i$, it writes $\iota_i(x)\,\iota_0(s)$ as the composite of
the degree-zero map $s$ followed by $x$, and Mathlib's `ShiftedHom.mk₀_comp`
identifies this composite with $x\circ s$ (`ShiftedEnd.incl_mul_degreeZero`).
Applied with $0+i=i$, it writes $\iota_0(s)\,\iota_i(x)$ as $x$ followed by
the shift of $s$, which `ShiftedHom.comp_mk₀` identifies with $s[i]\circ x$
(`ShiftedEnd.degreeZero_mul_incl`).

## Transport by a functor

For an additive functor $F$ commuting with shifts and $e:F(X)\simeq Y$,
`ShiftedEnd.map_incl` in degree zero gives the class of
$e[0]\circ F_0(s)\circ e^{-1}$, where $F_0$ includes the shift comparison
of $F$. `ShiftedHom.map_mk₀` rewrites $F_0$ of the degree-zero map $s$ as the
degree-zero map $F(s)$, so the image is
$e[0]\circ\varepsilon_{F(X)}\circ F(s)\circ e^{-1}$, where $\varepsilon$ is
the inverse of the shift-by-zero comparison $Z[0]\simeq Z$. Naturality of
$\varepsilon$ moves $e[0]$ past it, giving
$\varepsilon_Y\circ e\circ F(s)\circ e^{-1}$, which is the degree-zero class
of $e\circ F(s)\circ e^{-1}$ (`ShiftedEnd.map_degreeZero`).

## The tensor unit

Let $C$ be monoidal with unit $\mathbf 1$ and let $s\in\operatorname{End}(\mathbf 1)$.
The proof of `ShiftedEnd.unit_naturality` considers the natural
endomorphism $a$ of the identity functor obtained by conjugating the natural
transformation $s\otimes-$ by the left unitor:
$$
a_T=\lambda_T\circ(s\otimes 1_T)\circ\lambda_T^{-1}.
$$

* The hypotheses say that left tensoring by $\mathbf 1$ commutes with shifts
  and that $\lambda$ and $s\otimes-$ respect the shift comparisons. Mathlib's
  instances for inverses of natural isomorphisms and for composites then
  make $a$ compatible with shifts, where the identity functor carries its
  trivial shift comparison.
* At the unit, `unitors_equal` and `unitors_inv_equal` replace
  $\lambda_{\mathbf 1}$ by $\rho_{\mathbf 1}$, and `rightUnitor_naturality`
  gives $a_{\mathbf 1}=s$.
* `NatTrans.shift_app_comm` at $\mathbf 1$, with the identity comparison
  `Functor.commShiftIso_id_hom_app`, gives $a_{\mathbf 1[i]}=a_{\mathbf 1}[i]=s[i]$.
* Naturality of $a$ at $x:\mathbf 1\to\mathbf 1[i]$ now reads
  $x\circ s=s[i]\circ x$.

By the two multiplication formulas this says
$\iota_0(s)\,\iota_i(x)=\iota_i(x)\,\iota_0(s)$ for every homogeneous element.
`ShiftedEnd.degreeZero_commute` extends the equality to all of $E(\mathbf 1)$ by
induction on the direct sum (`DirectSum.induction_on`): the zero case is
`Commute.zero_right` and sums are handled by `Commute.add_right`.

The main theorem assembles these lemmas into the three clauses of the statement.
