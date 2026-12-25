# Proof of the weighted unit comparison under splitting

`Langlands.Stabilization.Descent.splittingWeightedUnit` proves
`SplittingWeightedUnitStatement`. It follows the local reduction and the
product argument of C. Mœglin and J.-L. Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2 (2016), VII.2.1–2.2, pp. 775–779
(`moeglin-waldspurger-2016-twisted-stabilization-2`). The proof uses the
theorem `Langlands.Endoscopy.Weighted.Unramified.semisimpleExtension` from
`Langlands.Endoscopy.Weighted.SemisimpleExtensionProof` and otherwise only
linear algebra.

The three private lemmas give the local conclusions. The theorem then
combines them on pure tensors.

## Unramified places

`unramified_compare` shows $r=e$ from `UnramifiedUnitExpansion r e`.
Both forms are evaluated on the same distribution $x$ and the two finite
sums are compared term by term. The common real coefficient $c_i$ is
factored out of each summand. It remains to show that the $i$th
transferred and endoscopic evaluations of $\delta_i(x)$ agree.

This is the second component of `semisimpleExtension`, that is,
`SemisimpleIdentityStatement`, applied with index type $I$ to the family
$P$. Its hypotheses are supplied by the expansion. These are the regular
identity `RegularData.OnRegular P`, the class data $H_i$ with
`ClassData.LocalExpansions`, a class shift chosen from the nonempty type
`ClassShifts (H i)`, and the membership of $\delta_i(x)$ in the geometric
subspace of the stable filter. The identity asserts that endoscopic
evaluation equals transferred evaluation. It is used in reverse. Linear
extensionality (`LinearMap.ext`) gives equality of the two linear forms.

## Ramified places

`ramified_term_zero` shows that a `RamifiedUnitTerm` is the zero form.
Unfold $r(x)=R.r(y)$ with $y=T^*(\delta(x))$, where $T$ is the test map of
the term. Suppose $R.r(y)\neq 0$. Apply $R.r$ to the eigen-relation
$\chi(g)\,\pi(g)y=y$, use linearity and then invariance of $R.r$ on the
translates of $y$:
\[
  \chi(g)\, R.r(y)=R.r(y).
\]
Cancelling the nonzero factor $R.r(y)$ gives $\chi(g)=1$ in $\mathbf C$ for
every $g$. Then $\chi=1$ as a homomorphism to $\mathbf C^\times$, by
`MonoidHom.ext` and `Units.ext`. This contradicts $\chi\ne 1$, so
$R.r(y)=0$.

`ramified_zero` shows that a `RamifiedUnitExpansion` is zero. Each summand
of its finite sum is a coefficient times a vanishing term.

## Assembly over the finite set

For each place $v$ and local Levi index $j$, the theorem proves
$(r_{v,j})\circ T_v=e_{v,j}$ when $v$ is good, by `unramified_compare`. It
proves $(r_{v,j})\circ T_v=0$ when $v$ is not good, by `ramified_zero`.
This is the first conclusion.

For the two global conclusions, `PiTensorProduct.ext` together with
`MultilinearMap.ext` reduces equality of linear forms on
$\bigotimes_{v\in U} A_v$ to pure tensors $\otimes_v x_v$. The tensor
transfer acts factor by factor (`PiTensorProduct.map_tprod`). Then the
ordinary splitting hypothesis expands $R$ applied to
$\otimes_v T_v(x_v)$.

* If every place is good, the endoscopic splitting hypothesis expands $E$
  as well. The two sums agree term by term. In each product the factor
  $r_{v,j_v}(T_v x_v)$ is replaced by $e_{v,j_v}(x_v)$.
* Otherwise choose a place $b$ that is not good. For every tuple $j$ of
  local Levis the factor at $b$ is $r_{b,j_b}(T_b x_b)=0$. Each product
  therefore vanishes (`Finset.prod_eq_zero`), and so does the sum. No
  expansion of $E$ is used in this case.
