# The paired Levi operator on Whittaker functionals

`Langlands.Endoscopy.Tempered.leviNormalization` proves
[`LeviNormalizationStatement`](LeviNormalizationStatement.md) at all six
universe levels. The convention for the paired map comes from AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.10, p. 30. The product calculation in Lemma 6.3.1,
pp. 106–107, motivates this conditional step toward the generic-action
hypothesis of §D.2, pp. 181–182. The matching and character identities and
the normalizations on the individual factors remain hypotheses.

## Passing from the Levi to the product

Write $M=P.M$, $H=\prod_i H_i$, $\delta=w.\mathrm{levi}$ and
$\eta=\alpha\delta\alpha^{-1}$. Then $\eta$ is continuous, and
$\eta(g)_i=\theta_i(g_i)$ by the compatibility hypothesis and surjectivity
of $\alpha$. Iterating $\alpha\delta=\eta\alpha$ shows that the same
positive exponent works for $\delta$ and $\eta$.

Fix a class $a$ and put $\sigma_a=\boxtimes_i\rho_{a,i}$. The source of
$A_a$ has action $\pi_a\circ\delta^{-1}$. Evaluating its intertwining
relation at $\delta(h)$ gives
$A_a\pi_a(h)=\pi_a(\delta(h))A_a$. Because $e_a$ intertwines $\pi_a$
with $\sigma_a\circ\alpha$, the operator $C_a=e_a A_a e_a^{-1}$ satisfies

$$
C_a\sigma_a(\alpha(h))=\sigma_a(\eta(\alpha(h)))C_a.
$$

Thus `transport_extension` realizes $C_a$ as an `Extension` for $\eta$.
It also proves, for each Schwartz–Bruhat test $f$ on $H$,

$$
\Theta_{\sigma_a,C_a}^{\prod_i\mu_i}(f)
=\Theta_{\pi_a,A_a}^{\nu}(f\circ\alpha),
$$

where $\Theta$ denotes `BaseChange.twistedDistribution`. Admissibility of
$\sigma_a$ follows from `FiniteTensor.isAdmissible_external`, and that of
its pullback follows from `isAdmissible_of_equiv`. First
`twistedDistribution_eq_of_equivalent` conjugates both the action and the
operator by $e_a$. Then `twistedDistribution_comp_equiv` pushes $\nu$
forward to the specified product measure and pulls the test back by
$\alpha^{-1}$, recovering $f$.

Sum this equality with weights $c_a$ on product tests. The assumed Levi
identity gives exactly the product of matched values for the family $C_a$.
Together with existence of matches, the residual sum with weights $c_a p_a$
and the individual identities away from $r$, this gives the character
hypotheses of [`blockExtension`](BlockExtensionProof.md). The factors are
admissible and irreducible and the external products pairwise inequivalent
by hypothesis. Its operator conclusion gives $C_a=p_a\bigotimes_i B_{a,i}$
when $c_a\ne 0$. Evaluation at $e_a y$ yields

$$
e_a(A_a y)=p_a\left(\bigotimes_i B_{a,i}\right)(e_a y).
$$

## Slicing an arbitrary functional

Fix such an $a$ and suppress it from the notation. For a Levi Whittaker
functional $\omega$, let $\Omega=\omega\circ e^{-1}$. Write $t(y)$ for
the pure tensor of the tuple $y$, and $y[i:=v]$ for the tuple obtained by
replacing entry $i$ with $v$. The linear map

$$
\ell_{y,i}(v)=\Omega(t(y[i:=v]))
$$

is the composition of $\Omega$ with `MultilinearMap.toLinearMap` applied
to the pure tensor map. For $h\in N_i$, the image under $\alpha$ of
$\mathrm{axis}_i(h)\in U$ has $h$ at $i$ and identities elsewhere. By
`FiniteTensor.external_mulSingle` and `FiniteTensor.map_slot_tprod_update`,
its action replaces $v$ by $\rho_i(h)v$. Intertwining by $e^{-1}$ and
applying $\omega$ gives

$$
\ell_{y,i}(\rho_i(h)v)=\chi(\mathrm{axis}_i(h))\ell_{y,i}(v)
=\psi_i(h)\ell_{y,i}(v).
$$

This proves the slice property used twice in `whittaker_of_tensor`.

* If the Levi functional space is nontrivial, choose $\omega\ne 0$.
  Some $t(y)$ satisfies $\Omega(t(y))\ne 0$, since `PiTensorProduct.ext`
  would otherwise give $\Omega=0$ and hence $\omega=0$. At every $i$ the
  slice takes this nonzero value at $y_i$, proving factor genericity.
* Suppose every factor functional is fixed by $d_i B_i$, where $d_r=p$
  and $d_i=1$ elsewhere. Put $z_i=d_i B_i y_i$. For a finite set $S$ of
  indices use $z$ on $S$ and $y$ elsewhere. In `fixed_of_slices`, induction
  on $S$ shows that $\Omega$ on the resulting pure tensor always equals
  $\Omega(t(y))$. Inserting a fresh $i$ changes only $y_i$ to $z_i$, so
  invariance of the slice with all the other entries held at their present
  values proves the step. Taking all indices and using multilinearity with
  $\prod_i d_i=p$ gives $\Omega\circ(p\bigotimes_i B_i)=\Omega$ on pure
  tensors, hence everywhere by `PiTensorProduct.ext`. The operator identity
  and $\Omega\circ e=\omega$ give $\omega\circ A=\omega$.

The argument uses only the prescribed axes and character restrictions. It
requires neither a product decomposition of $U$ nor a factorization of
$\omega$.
