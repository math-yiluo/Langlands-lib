# Adjoining the split root to a transformed sector

This construction supplies the incident sector in the transformed
comparison of `ChamberCayleyExpansion`. Its motivation is the common
Taylor expansion in Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3),
pp. 122–123, here in the ordinary connected real setting.

Let $v$ be regular for a finite arrangement $W$, and let a continuous
linear form $p$ vanish at $v$ and take value one on $e$.
`Walls.adjoin` adds $p$ to the arrangement. To check independence with
an old form, evaluate a putative dependence at $v$ and then at $e$.
`Walls.exists_side` gives a new sector contained in the old sector of
$v$, with $p$ positive. Its closure contains $v$ since $v+te$ belongs
to it for all sufficiently small $t>0$. The direction $v$ is simple in
the new arrangement.

For any `Cayley.Wall`, `Wall.exists_splitForm` uses a common point along
the wall and `exists_cayley_split_root`. The real root of the transformed
Cartan reads the coefficient of the split vector in the decomposition
as an element of the old root kernel plus a multiple of this vector.
The formula for the projection places its image in that kernel.
Consequently the real part of the root on the transformed Lie algebra
vanishes on the projection and evaluates to one on the split vector.

Given a transformed arrangement with the projected direction regular,
`Wall.exists_branch` applies the preceding construction. A regular value
formula in an outside chart on the old sector restricts to the smaller
sector on the split side, giving `Wall.Branch` and `Branch.Reads` for
the same chart, coordinate map and scalars.
