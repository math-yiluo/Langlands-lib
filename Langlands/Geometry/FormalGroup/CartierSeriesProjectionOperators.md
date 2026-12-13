# Dilation and weights on the projected covector

Let $p$ be prime and let $R$ be a commutative ring of characteristic $p$.
For a projectable Cartier series $x$, dilation and multiplication of its
coefficients by a weight preserve projectability. Indeed, dilation divides
the input exponent by $p$ in the coefficient formula below the truncation
bound, and multiplication by a weight preserves ideal membership.

The following compatibilities are derived from the substitution formulas
and the projection by stabilized Artin–Hasse coordinates.

* `Projectable.project_dilate` identifies projection after dilation with
  Verschiebung for $R$ an algebra over a perfect field $k$ of characteristic
  $p$. At entry $-i$ the relevant coefficients are below the truncation
  bound. Replacing the grid index $N$ by $N+1$ and $i$ by $i+1$ gives the
  same ordinary coordinate and divides each sampled exponent by $p$.
* `Projectable.project_scale_coeff` applies to a sequence $r_i$ in $R$
  with $r_{i+1}^p=r_i$. Scaling by its weight multiplies entry $-i$ by
  $r_i$, since on grid $N$ it rescales the variable by $r_N$.
* `Projectable.rootWeight` takes such a sequence in the base field to the
  weight of its images in $R$. For $k$ perfect of characteristic $p$,
  `Projectable.project_scale_roots` identifies this action with scalar
  multiplication by the Teichmüller lift of $r_0$.

For the last identity `coeff_mul_teich` proves in arbitrary commutative
rings that multiplying a Witt vector by $[t]$ multiplies coordinate $j$
by $t^{p^j}$. The proof compares ghost components with $p$ invertible,
then uses polynomial rings over the integers and rationals to specialize
this identity. In a sufficiently long covector window, the scalar is
twisted by inverse Frobenius $N$ times and so becomes $[r_N]$. At position
$N-i$ its multiplier is exactly the image of $r_i$.
