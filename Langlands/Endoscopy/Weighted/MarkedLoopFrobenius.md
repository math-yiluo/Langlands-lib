# Coefficient change and gluing to the marked Picard group

Let $X$ be a smooth separated curve over a perfect field $k$. Choose
a finite set $s$ of closed points with formal coordinates, a test
$T=\operatorname{Spec} R$ over a parameter scheme $A$ via $f$, and an
automorphism $e$ of the $k$-algebra $R$ with $f\circ\operatorname{Spec}(e)=f$.
Write $U$ for the complement of the fibres of $s$ in $X_T$. The map of
$X_T$ induced by $e$ preserves $U$. The isomorphism `awayShift` uses
`FamilyDisc.awayMap` in both directions. Its inverse laws follow after
composition with the open immersion, by the functoriality of base change.
The square `awayShift_square` uses the curve automorphism over the fixed
coefficient scheme of the parameter.

Use the affine smooth commutative centralizer, Higgs reference pair and
disc sections of `OpenFrameEquivalence`. Via `openFrameEquivalence`,
local Picard modification tuples identify with classes of torsors framed
on $U$. The automorphism `loopShift` is pullback of these framed torsors
along the square, transported to the tuples. Its multiplicativity follows
from `restrictClassesEquiv` and the multiplicativity of the identification.
`loopShift_apply` computes it on the class of any framed torsor.

Suppose the parameter carries a mark and the rigidified Picard functor
has a representing group $Y$. Take the gerbe presentation, regularity,
puncture sections and mark data of `markedLoopHom`, with the mark on $U$.
For a tuple $z$ let $g(z)$ denote the glued marked point. Then
`markedLoopHom_shift` proves
$$
 g(\operatorname{loopShift}_e z)=g(z)\circ\operatorname{Spec}(e)
$$
as points over $A$. Choose a torsor with open frame representing $z$.
Apply `markedLoopHom_frameLoops` to this representative and its pullback.
The result follows from `framedPoint_shift_open`, since these two points
are given by evaluation of the respective open frames at the mark.

For $k$ finite, $A=\operatorname{Spec} k$ and $R=\bar k$, take $e$ to be
`FiniteField.geometricFrobenius`, the inverse of the cardinality power.
The structure map `geometricProjection` is fixed. The resulting
`loopFrobenius` intertwines gluing with `geometricFrobeniusOnPoints`
by `markedLoopHom_frobenius`. This computes the action using the open
frame description. A factorwise formula on the local tuples would also
require compatibility of the individual local coordinates with pullback.
