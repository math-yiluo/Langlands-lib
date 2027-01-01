# Controlling the scalar normalizers at a real place

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§1.10, pp. 22–23, describes a real normalizer as a constant times reciprocal
linear factors and possibly a gamma quotient. The opposite factor is
conjugate along the imaginary axis. In §5.2, p. 123, (5)–(6), the real
parts in the reciprocal factors belong to a fixed discrete subgroup. These
formulas motivate the explicit estimates in `RealRootStripStatement`.

A pair $(r,s)$ has scale $B$ in `HasRootStrip` if $B\ge 0$, it satisfies
`IsOppositePair`, and at each $z$ with $B|\Re z|\le 1$ the regularized
quotient `axisRatio r s` is analytic and has modulus at most
$\exp(B|\Re z|)$. Scale zero gives the whole plane and bound one. The
statement gives the following rules.

* Nonzero constants paired with their conjugates have scale zero.
* For $a\in\mathbb R$, the pair $1/(a+z),1/(a-z)$ has scale $4/|a|$,
  taken as zero for $a=0$. In that case the quotient extends as $-1$.
  Otherwise $|a+z|\ge 3|a|/4$ in the strip, and the two moduli $|a\pm z|$
  differ by at most $2|\Re z|$. A fixed positive lower bound for nonzero
  $|a|$ thus suffices for uniform scales.
* For $N\in\{0,1\}$, `realGammaFactor` is
  $\Gamma((z+N)/2)/\Gamma((z+N+1)/2)$. Pairing it with its value at $-z$
  gives scale eight. For $N=0$ the quotient is the one bounded in
  `RealRootGammaStatement`. For $N=1$ it is the negative of the same
  regularized quotient at $-z$ by the recurrence.
* Applying $z\mapsto it+bz$ to both arguments multiplies the scale by
  $|b|$ for nonzero real $b$ and any real $t$. This allows the imaginary
  central parameter and the coroot multiple to enter independently in each
  factor. Finite products of pairs have the sum of their scales.

These rules use the meromorphic functions with their actual poles. The
analytic estimates are on the quotient after regularization. Off the
imaginary axis ordinary division suffices within the specified strips.

For roots $\alpha$ in a finite set, let $v_\alpha$ be the restricted root
and let $B_\alpha$ be a scale for the corresponding pair. For any direction
$\xi$ and positive $L$ with $B_\alpha |\xi(v_\alpha)|\le L$ for every
root, the statement gives `HasHalfShiftBound` at radius $1/L$ for every
base point. Indeed the half shift has scaled real part in absolute value
at most $1/2$, and $\exp(1/2)\le 2$. This supplies the scalar estimate of
`RationalWeightStatement` when the factors have this form. The rules leave
the identification of normalizers and the bounds for the normalized
operators to the representation theory.
