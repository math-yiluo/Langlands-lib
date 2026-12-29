# Sector jumps from regular value formulas

This is a criterion for the chamber step in Mœglin–Waldspurger, vol. 1,
I.5.2, proof of (3), pp. 122–123. It concerns ordinary connected real
groups with measured Cartans. It separates the computation of regular
values from the proof of estimates for all derivatives.

For an elliptic family $B$, an arrangement $W$ and sector functions
$F_c(x)$, `Cayley.Across` requires the following at every simple wall
point $v$ incident on distinct sectors $c,d$. For all sufficiently small
$r>0$, uniformly in the test $x$, the difference $F_c(x)-F_d(x)$ has
`Cayley.Jet` at the direction $rv$. In particular its derivatives at
$t(rv)$, evaluated on any fixed tuple of directions, are words in the
outside charts. The scale can depend on the direction and the sectors.

`Cayley.Expansion` assumes the following regular value data for the walls
of `Source.Coordinates`.

* For each $x$ there is a Schwartz function on the zero group. Its
  invariant integral in the source Cartan is given on each regular
  sector by a common nonzero scalar times the corresponding function
  $F_c(x)$ in source coordinates. These functions are smooth at zero.
* On a Cayley wall over a simple source ray with split rank increasing
  by one, the transformed Cartan has an incident sector on the split
  side with an outside chart. The precise measures, lift and ray
  conditions are those of `Expansion.target`. The invariant integral
  of the same Schwartz function satisfies `Branch.Reads` there. The
  choice of sector and chart is independent of $x$.

`Expansion.across` proves `Across` from these hypotheses. Lift $v$ by the
surjective coordinate map. The unique vanishing form determines a root.
In the noncompact imaginary case `Coordinates.rootRay` and
`RootRay.exists_wall` construct the wall, so `Branch.comparison` applies
at every sufficiently small scale. The derivative words follow from
`Comparison.words` and `Jet.sub_iff`. Reversing the sectors multiplies
the difference by $-1$. In the other case `Coordinates.avoids` and
`Source.equal` give zero differences order by order along the ray. This
persists after every positive dilation.

`Across` is preserved by finite sums and multiplication by a common
smooth factor that may depend on the test. These statements use addition
and multiplication of jets and finite intersection of eventual conditions.
`EllipticFamily.jump_of_across` chooses one positive scale for each
meeting pair. It uses preservation of simplicity and closure under
positive scaling and applies `jump_of_words` to obtain `Jump`. Identical
sectors have zero difference directly. No existence of the regular value
formulas in general twisted spaces is asserted.
