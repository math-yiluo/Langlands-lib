# Regularized sums over Levi subgroups

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5(1), II.1.7(12) and II.1.9(4)–(5), use finite sums of equisingular
integrals to evaluate weighted integrals at a possibly singular element $\gamma$.
These definitions take numerical input for fixed $\gamma$, test function and
measures. They do not construct the distributions or their measures.

The root model uses the split component $a$ of the original Levi. The indices
$L,K$ in `leviSpaces R a` represent split components as subspaces of $a$.
Consequently $L\le K$ means that the Levi for $L$ contains the Levi for $K$.
Write $[r]_L$ for `leviCorrection R a L r`, the scalar of the induced family.

* `correctedSum` is $\sum_L [r(t)]_L J(t,L)$. In II.1.5(1) one takes the
  ordinary family and $J_L(t\gamma,\omega,f)$. In II.1.9(4) one takes the
  scaled family and the equisingular invariant integral $I_L^G(t\gamma,f)$,
  using the identification in the proof of (4).
* `correctedLimit` applies `limUnder` as $t$ tends to one within the
  general-position set $D$. Its use as a limiting value requires convergence
  and a nontrivial filter.
* `inducedSum` is the inner sum $\sum_{L\le K} w(t,K,L)J(t,L)$ of the
  proof of (4). Here $w(t,K,L)$ represents the ordinary coefficient
  $r_K^L(\gamma,t)$ of II.1.7(12), starting at the Levi for $K$.
* `inducedComparison` is $\sum_K [c]_K J_0(K)$ in (5), with $c$ the comparison
  family at one and $J_0(K)=I_K^G(\gamma^K,f)$ evaluated on the distribution
  induced to the Levi for $K$.
