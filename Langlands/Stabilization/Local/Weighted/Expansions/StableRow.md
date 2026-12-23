# One Levi summand of the stable expansion

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.5(1), pp. 285–286, II.3.6(4), p. 288, and II.3.7(1)–(6), pp. 289–292,
use two levels of endoscopic parameters. `StableRow` packages the inner
level at a fixed Levi $\tilde L$ above $\tilde M$, including the case
$\tilde L=\tilde G$. It uses common numerator coordinates on the split
component of $\tilde M$ and fixed compatible Haar measures.

* The source filter $p$ and stable sums $s$ specify the fibre at $\tilde M$.
  The tests `B` and restriction `r` specify induction to $\tilde L$.
  The orbital basis `D`, scaled roots `S`, relative rank `n` and weights
  `b` give `rho`, the restriction of `rationalRhoJ` to stable inputs.
  The positive denominator $N$ and the normalized absolute value are those
  of `RationalSpace`. Use the same sign convention for all terms of a row.
* `U` indexes the nonidentity parameters for $\tilde L$. For each
  elliptic entry of `E` and surviving class $J$, `smaller` is the
  corresponding coefficient in its own quotient. `projected` includes
  the germ space and projects the quotient via `hU` and `ha`, giving zero
  off this support. `sigma` is `sigmaJ`, so each such projection enters
  with the negative of the factor $i_M(L,L')$.
* `evaluate` contracts the second factor of a tensor $u\otimes x$ with a
  linear functional $f$ and returns the germ $f(x)u$. The distribution
  quotient may be ordinary or stable. When using the signed inversion of
  `RationalExpansion`, absorb $(-1)^n$ into the evaluating functional on
  both sides of the comparison.

`StableRow.projection` builds a `LeviProjection` for the passage to
II.3.7(3) from ambient nonidentity parameters and their images at each
Levi. The projected identity is `none`, elliptic with index one. For a
nonidentity image `some i` the ellipticity and center index come from the
local `WeightedTransfer` datum, as they do for the ambient index. `indices`
returns the relevant finite set of lattice classes in either case.
The projection of parameters, orbital data, smaller coefficients and
comparison inclusions are inputs to these definitions.
