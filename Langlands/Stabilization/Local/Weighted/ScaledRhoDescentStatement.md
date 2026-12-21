# Descent of scaled coefficients under induction

`ScaledRhoDescent` gives the finite summation argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.8(9)–(10), p. 208. It expresses how the ordinary descent
formula of II.1.4(4) and the comparisons of II.1.8(7)–(8) imply the
scaled descent formula.

For $M\subseteq L$, take $E=\mathfrak a_M$ and
$a=\mathfrak a_L$. Let $T$ denote the scaled roots at $M$ and $T'$
the distinct nonzero restrictions to $a$. The functions $\rho,\rho'$
represent the scaled coefficients at a unipotent element of $M$ and
at an element in its induced orbit in $L$. Let $r$ sum the projections
of $\rho$ on each fibre of restriction to $a$.

* `EqualRaySums` means equality of sums on each positive rational ray
  represented in either of two finite sets. The first assertion says
  that projecting coefficients and adding over fibres preserves this
  relation after discarding zero restrictions. The sets can be different.
* Fix $\alpha\in T'$. Inside $G_\alpha$ the scaled roots at $M$ are
  the set $S$ of roots in $T$ restricting to integral multiples of
  $\alpha$, including zero as a possible restriction. The scaled roots
  at $L$ form the set $S'$ of nonzero restrictions of $S$. By (7) one
  uses the original scaled coefficients on both sets. The hypothesis
  supplies ordinary roots $U$ and ordinary coefficients $\tau,\tau'$
  for this group, with (8) at both levels and ordinary descent between
  them. The ordinary data may depend on $\alpha$.

The conclusion first equates the sums of $\rho'$ and $r$ over all
positive integer multiples of $\alpha$ in $T'$, as in (10). These are
exactly the terms on the positive ray of $\alpha$ in $S'$. Applying
the conclusion at every $\alpha$ isolates the individual terms and
gives $\rho'(\alpha)=r(\alpha)$, formula (9). This formulation uses
all integral selections at once, so it needs no maximality hypothesis
on $L$. The identification of the orbits and the ordinary descent formula
in each auxiliary group are inputs to this argument.
