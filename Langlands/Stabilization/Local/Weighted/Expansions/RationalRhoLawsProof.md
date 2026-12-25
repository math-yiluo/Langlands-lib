# Evaluation, projection and rank zero for the rational orbital coefficients

`rationalRhoLaws` proves `RationalRhoLawsStatement` in its full universe
generality (parameters `u v w z s w'`). It is the conjunction of
`rationalRhoEvaluation`, `rationalRhoClassProjection` and
`rationalRhoEmpty`. The proof uses `rationalSpaceLaws` (module
`RationalSpaceLawsProof`) for the rational germ spaces and `orbitalAnn_le`
(module `RhoLawsProof`) for the annihilators.

**Source.** C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), source ID
`moeglin-waldspurger-2016-twisted-stabilization-1`, in three places.

* II.3.2 (printed pp. 279–282): the inverse expression (3) on p. 281, with
  the sign $(-1)^{a_{\tilde M}-a_{\tilde L}}$; the definition (5) of
  $\rho^{\tilde G}_J(\gamma,a)$ and the normalization (6) on p. 282.
* II.3.3 (printed pp. 282–283): property (i) of the Proposition on p. 283,
  which writes $\rho^G_J$ as the composite of $\rho^{G_J}_J$ with the
  projection from the quotient by $\operatorname{Ann}^{G_J}_{\mathrm{unip}}$
  to the quotient by $\operatorname{Ann}^G_{\mathrm{unip}}$.
* II.3.4 (printed pp. 284–285): the definition (1) on p. 284, the remark
  there that $\rho^{\tilde G}_\emptyset(\gamma,a)=\gamma$ when
  $\tilde M=\tilde G$, and Remarque (3) on p. 285. There the system of
  functions $B$ is trivial, and
  $\mathcal J^{\tilde G}_{\tilde M}(B_{\mathcal O})\subseteq\mathcal J^{\tilde G}_{\tilde M}$.
  For $J$ in the smaller set the two definitions of $\rho^{\tilde G}_J$
  agree, and for the remaining $J$ the term $\rho^{\tilde G}_J$ of 3.2 is
  zero.

**Normalization.** It is the one of `RationalSpace`. The torus is split
with coordinates indexed by `I`. A rational root is written $m/N$, with
numerator $m\in\mathbb Z^I$ and one positive denominator $N$ for all the
roots; the root sets `S, S'` and the lattice `J` are in numerator
coordinates. Near $1$ the character $\alpha=m/N$ is evaluated by
`rationalEval`, through the exponential chart of $F$. The factor of a
root is `rationalLog F N m t` $=\log|\alpha(t)-\alpha(t)^{-1}|_F$, with the
residue-normalized absolute value $|\varpi|_F=q^{-1}$. Functions are taken
as germs at $1$ modulo Haar-null sets (`atOne`). Haar measures are fixed,
which identifies the lines $\mathrm{Mes}(M(F))^*$ with $\mathbb C$. $B$ is
a basis of the distributions at the filter $L$; in the orbital
application these are normalized orbital integrals at the semisimple
class, and $r$ is test restriction. The class sum
`rationalClassSum F N S n J b` is
$\sum_{C\in\texttt{basesIn}(S,n,J)} b(C)\prod_{m\in C}\texttt{rationalLog}(m)$.
The weights $b_i$ are arbitrary real functions on bases; in (5) and in
II.3.4(1) they are the signed volumes $m(\alpha,\gamma)\operatorname{sgn}(\alpha,\gamma)$,
respectively $m(\alpha,\gamma,B_{\mathcal O})\operatorname{sgn}(\alpha,\gamma,B_{\mathcal O})$.
The rank sign is $(-1)^n$, with $n$ the relative rank. The proof uses none
of these choices beyond the definitions.

## Evaluation (`rationalRhoEvaluation`)

`rationalSpaceLaws F I N hN` gives, for every $S$, $n$, $J$ and weight
$b$, that the germ of `rationalClassSum F N S n J b` lies in
`rationalU F N S n J`. Applied to each $b_i$ this is the membership witness
`hb` of the statement. On $B_i$, `Module.Basis.constr_basis` evaluates
`rationalRhoJ` to the pure tensor
$[\text{class sum}]\otimes\overline{B_i}$. `testCoefficient` contracts the
second factor against a test $f$; for a pure tensor this gives
$B_i(r(f))$ times the germ, by definition (`rfl`). For
$(-1)^n\cdot$`rationalRhoJ`, linearity of `testCoefficient` and of `germ`
gives $(-1)^n B_i(r(f))$ times the germ. Commuting the two scalars
(`smul_comm`) writes this as $B_i(r(f))$ times the germ of $(-1)^n$ times
the class sum, the sign of II.3.2(3).

## Projection (`rationalRhoClassProjection`)

The statement assumes $S'\subseteq S$, the inclusion
$\operatorname{im} r\subseteq\operatorname{im} r'$ of restriction images,
and that on every base $C$ of `basesIn S n J` the weight $b_i(C)$ equals
$b'_i(C)$ if $C\subseteq S'$ and vanishes otherwise.

* `classes_mono`: an enumeration of $n$ roots that is permitted in $S'$ is
  permitted in $S$ and has the same lattice, so every class for $S'$ is a
  class for $S$. `rationalU_mono` applies the same argument to the spanning
  sets of the rational germ spaces, which gives
  `rationalU F N S' n J ≤ rationalU F N S n J`.
* If $S'$ is `rootsIn S J`, the restriction law of `rationalSpaceLaws` with
  $K=J$ gives equality of the two germ spaces. This is the independence of
  $U_J$ from the ambient space noted on p. 279, in rational coordinates.
* `filter_bases`: the bases of $J$ in $S'$ are the bases of $J$ in $S$
  contained in $S'$. A base of $J$ in $S$ inside $S'$ is enumerated by
  roots of $S'$; conversely an enumeration permitted in $S'$ is permitted
  in $S$. With `Finset.sum_filter` the class sum for $S'$ and $b'_i$
  becomes the sum over the bases of $J$ in $S$ of
  $(\text{if } C\subseteq S' \text{ then } b'_i(C) \text{ else } 0)$ times
  the product. By the weight hypothesis it equals the class sum for $S$ and
  $b_i$.
* Vanishing: if $J$ is not a class for $S'$, then `basesIn S' n J` is empty
  (`nonempty_basesIn`). The class sum for $S'$ is the empty sum, and by
  the previous identity the class sum for $S$ is zero. So `rationalRhoJ`
  for $S$ sends each $B_i$ to $0\otimes\overline{B_i}=0$, and
  `Module.Basis.ext` shows that it is zero. With equal restriction maps and
  $S'$ the retained subset of the roots, this models the vanishing in
  Remarque (3) of II.3.4.
* `orbitalAnn_le` turns the inclusion of restriction images into
  $\operatorname{Ann}(r')\subseteq\operatorname{Ann}(r)$, so the quotient
  map in $\pi$ is defined. By `TensorProduct.map_tmul`, $\pi$ sends the
  value of the primed coefficient on $B_i$ to the pure tensor of the
  primed class sum, viewed in the larger space, with the class of $B_i$
  modulo $\operatorname{Ann}(r)$. The class sum identity makes this the
  value of the unprimed coefficient, and `Module.Basis.ext` gives
  $\pi\circ\rho'=\rho$. For $S'$ the roots of $S$ in $J$ every base of $J$
  is retained, and this is property (i) of the Proposition of II.3.3 on
  p. 283.

## Rank zero (`rationalRhoEmpty`)

The restriction is the identity of $A.Q$. A distribution in
`orbitalAnn L r` kills every test, so it is zero as a linear functional
and the annihilator is $\bot$. The rank zero law of `rationalSpaceLaws`
gives `rationalU F N S 0 ⊥` as the span of the germ of the constant
function $1$, which therefore lies in it. By `basesIn_zero`, $\varnothing$
is the only base of rank zero. The class sum reduces to
$b_i(\varnothing)=1$ times the empty product, the constant function $1$.
So `rationalRhoJ` agrees with $\gamma\mapsto 1\otimes\overline{\gamma}$ on
the basis, hence everywhere. This is (6) on p. 282, and the remark
$\rho^{\tilde G}_\emptyset(\gamma,a)=\gamma$ on p. 284, under
$U_\emptyset\simeq\mathbb C$.
