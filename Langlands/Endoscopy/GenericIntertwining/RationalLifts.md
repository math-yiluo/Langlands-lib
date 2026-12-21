# Transport of Levi subgroups and composition of rational lifts

`RationalWeyl.Positions` records the transported source, the middle and the
pulled back target cocharacters on the same split torus, for representatives
$g,h$ of two successive lifts. The second representative must normalize
the torus. With `Level` and `BlockPairings`, this gives actual lifts
`Positions.first` and `Positions.second` of the three dynamic parabolics
on rational points.

Indeed, strict decrease and positivity imply that each signed single
weight or pair value is nonzero. Thus the three pairings of a relative
root vanish simultaneously. Applying the zero-root criterion for
dynamic centralizer inclusion in both directions gives the common
centralizer as a subgroup functor. This proves the required comparisons
of Levi groups, reversing the last one because it was pulled back by
$h^{-1}$.

`Lift.composite` takes the representative $hgz$ for any element $z$ of
the source Levi. When $z$ is central there, `Lift.compositeProduct`
packages the correction for `LiftProduct`. For an arbitrary such product,
`moved_levi` shows that $z$ fixes the source cocharacter by checking
commutation on all test schemes. Conjugation by $h$ carries cocharacters
of the torus to cocharacters of the same torus. These facts supply the
remaining torus comparisons in `Positions.calibrated`, which invokes the
root-sign criterion for distance additivity and the measure comparison
of `RationalWeyl.calibrated`.

This construction is derived for AGIKMS, arXiv:2410.13504v3, §1.7
pp. 23–24 and §2.3 p. 41. The final calibration assumes a maximal move,
level membership of $h$, the root coordinates, smoothness and the three
convergent integral formulas. It does not select pinned representatives.
