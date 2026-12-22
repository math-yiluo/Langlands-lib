# Transfer over semisimple sets in the archimedean case

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I.5.2,
I.5.5–7 and I.5.9 (vol. 1, pp. 120–125, 130–134, 138–140), use distributions
supported over a prescribed semisimple set. This module specializes the
class parameter construction of `ArchTranspose` to those supports, on one
component at a time. The field has an `RCLike` structure.

Take parameters `C` as in `ArchIntegrals.Parameters` and finite sets $X,Y$
in the source and target parameter spaces, with $N(Y)\subseteq X$ for the
parameter norm. Assume the two `JordanParameter` properties. Each point has
a semisimple times commuting unipotent presentation, and the parameter is
constant under multiplication by such a unipotent element. Assume that on
semisimple elements membership of the parameter in $X$ or $Y$ detects
membership of the element in $O$ or $U$, respectively. These hypotheses
allow empty sets. Only semisimple members of $O,U$ affect the spaces.

* `sourceAt_eq_over` identifies the inverse image of $X$ with the set over
  $O$ using `JordanParameter.preimage`, retaining the rational orbit condition.
* `stableAt_eq_over` first uses finiteness of $Y$ to reduce the support
  condition to support in the inverse image of $Y$. The same preimage lemma
  downstairs, followed by pullback to the auxiliary group, gives `stableOver`.
* `transferOver` sends a continuous stable form $d$ to $d\circ L$. Here
  $L$ is a continuous linear map on the quotients satisfying the matching
  equations. The two identifications let `transferOn` prove membership in
  `sourceOver` using stable orbital continuity and density of the transfer
  rows. The finite rational orbit covers belong to the parameter hypotheses.
* `measuredOver` introduces the dual Haar lines of the target group downstairs
  and the source group. In Haar coordinates `measuredOver_pairing` reduces
  the transpose identity for the measured maps to `transferOver_apply`.

The existence of the parameters, the matching map, and the required analytic
properties is an input to this argument.
