# Infinitesimal characters on Cartan sums

For a parabolic pair with Levi $MA$, fix a complex split exponent $\nu$,
an infinitesimal character $\xi$ of $M$ and one $\chi$ of the ambient group.
`InducesCartanCharacter` requires that on every Cartan sum
$e:\mathfrak a\times T\simeq H$ given by addition, every representative
$l$ of $\xi$ on $T$ give a representative $L$ of $\chi$ on $H$ by
$L(e(a,t))=l(t)+\nu(a)$. When $\nu=0$, this just composes $l$ with the
projection to $T$.

`IsCartanLeviSplitting.inducesCartanCharacter` derives this condition from
one example of such a sum and one pair of representatives satisfying that
formula. The argument uses the parabolic center projection independently
of the representations on which these characters might occur.

* `representsCartanCharacter_iff_parameter` rewrites the slice character
  using `cartanSliceParameterCharacter_eq_complex`. The mirror Verma
  congruence for this parameter and uniqueness of its scalar identify the
  slice condition with `IsHarishChandraParameter` on the complexified Cartan.
* On real vectors the complex extension of $L$ agrees with
  `inductionParameter` by the defining addition formula. These vectors
  determine both complex-linear maps.
* Choose a center projection using the given example. The same projection
  works for every Cartan sum by `isHarishChandraParameter_of_centerProjection`.
  Its specialization at $\nu$ followed by $\xi$ therefore gives the ambient
  character on every sum. The original example identifies that character
  with $\chi$.
