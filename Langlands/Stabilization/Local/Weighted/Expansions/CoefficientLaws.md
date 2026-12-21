# What the tests determine

`CoefficientLawsStatement` formalizes the linear and analytic implications
in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.3.1–2, printed pp. 279–280. The proof of uniqueness there tests
the coefficient on all functions after the other terms in the expansion
have been determined. The assertions below concern this isolated term.

Use the notation $r:T\to D^*$ and $A_r$ of `Coefficient`. Vector spaces
are complex. Haar lines, when present, are included in $T$ and $D$.

* `TestProjectionStatement` gives $A_{r'}\subseteq A_r$ if
  $\operatorname{im}r\subseteq\operatorname{im}r'$.
  Whenever the annihilator inclusion holds, the map
  $V\otimes(D/A_{r'})\to V\otimes(D/A_r)$ is surjective. Testing its
  output on $t$ agrees with testing the input on $t'$ if $r(t)=r'(t')$.
* `TestInjectionStatement` states that the map from $V\otimes(D/A_r)$
  to $\operatorname{Hom}(T,V)$ is injective for finite-dimensional $V$.
  No finiteness of the distribution or test space is required.
* `TestUniquenessStatement` specializes to $V=U_J$ for a root family
  $S'\subseteq S$. Two such tensors agree if and only if their values
  on every test have representatives equivalent modulo a power saving
  on the domains for $S$. Here $S$ contains only nontrivial characters,
  $|\varpi|_F=q^{-1}$, and the radius $d$ tends to zero at one and is
  nonnegative and locally bounded by a positive multiple of
  $\sum_i|a_i-1|_F$. Both the exponent and the neighborhood may depend
  on the test, and the neighborhood may depend on the domain parameter.

These implications do not assert the inclusion of the actual images of
constant terms, the construction of $\tilde G_J$, or existence of an
expansion.
