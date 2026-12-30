# Transport of walls by lifted motions

A wall in [FacetIwahoriHecke](FacetIwahoriHecke.md) is a proper root level
set on the positions, with the root occurring in degree zero somewhere on
it. The proof uses the action on all grades and the affine action on the
positions. It does not require a lift to permute absolute root spaces.

If a root $a$ occurs at $(v,d)$, `Transport.Occurs.exists_supported` takes
a witness and retains just the root coordinates with the same value as $a$
on every $y-v$ for $y$ a position. The position equations show that this
selection is invariant under each transport permutation. Hence the result
is still a grade element. It has nonzero $a$ coordinate and belongs to the
cut at $d+(y-v)(a)$ for every $y$.

`Transport.Sends.exists_root` applies an additive grade equivalence
transporting all the cuts by an Iwahori–Weyl element $n$. When the root
is nonconstant on positions, one can choose a direction of positive value,
so the transported vector has zero toral part. It is nonzero, hence has a
nonzero root coordinate $b$. Membership in the transported cuts gives

$$
(ny-nv)(b) \ge (y-v)(a).
$$

Testing also at $v-(y-v)$ and using affinity gives equality. In particular,
$n$ takes the level of $a$ through $v$ exactly onto the level of $b$ through
$nv$, since its inverse preserves positions too.

`Chart.Lifts.sends` takes the grade equivalences of the carrying element
and uses [FacetHeckeFiltration](FacetHeckeFiltration.md). The preceding
argument at depth zero gives `Chart.Lifts.isWall_image`. Applying it to the
lift and its inverse proves `regular_iff` and `sameAlcove_iff`. The latter
uses `Transport.iwahoriWeyl_image_segment`, obtained by applying the affine
action to the rational segment parametrization.
