# A fibre of restriction is one twist orbit

This root datum calculation identifies the indices in a fibre of the
fixed torus restriction. It is used to group the absolute factors in
the normalizer calculation for Mœglin–Waldspurger I.6.3(13).
Assume that the diagram twist preserves the given base.

`regular_fixed` takes the sum of the positive coroots. This cocharacter
is fixed because the twist preserves the base. It lies in the image
of the diagram's fixed lattice and pairs nontrivially with every root.
In particular no root has zero restriction.

`fullRoot` sums the inverse translates of a root over the period of
the diagram. Repetitions are allowed. Evaluation on a cocharacter is
evaluation of the original root on its norm. The sum is nonzero by
evaluation on the regular fixed cocharacter. If the restriction of
$j$ is $m$ times that of $i$ for a positive integer $m$, the perfect
pairing gives the same relation between the full sums. Their inner
product for the canonical root form is positive, since the form is
positive definite on the span of the roots. Expanding this inner
product gives a pair of translates with positive Cartan pairing.

For equal restrictions, distinct translates in such a pair would have
a difference that is a root with zero restriction. Thus the translates
coincide. The converse follows from invariance of restriction.
`sameCycle_iff` gives the equivalence, `period_eq` the common minimal
period. Finally `fibre_product` and `fibre_sum` enumerate the fibre
without repetitions by iterating up to this minimal period, using
reduction modulo the period for surjectivity.
