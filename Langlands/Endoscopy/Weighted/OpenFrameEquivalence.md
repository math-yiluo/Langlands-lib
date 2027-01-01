# Multiplication of open Picard frames in disc coordinates

Let $X$ be a smooth separated curve over a perfect field $k$, let $R$ be a
commutative $k$-algebra and choose coordinates at finitely many closed points.
Let $U$ be their open complement in the family over $R$. For a parameter
$a$ over this test take an affine flat commutative centralizer $J$ locally
of finite presentation and the data of `loopPicardEquivalence` (invariant
map, reference Higgs pair, stabilizer evaluation, disc sections and open in
the field space). Write $J_a$ for the induced group on the family.

`openFrameEquivalence` gives a multiplicative equivalence from isomorphism
classes of $J_a$-torsors equipped with a section on $U$ to the product
`LoopPicard` of the local Grassmannians. It takes $(B,v)$ to the tuple
`frameLoops` of its local classes. Its inverse sends a tuple to the class of
the glued torsor with the canonical open section of `MarkedOpenSection`.

The construction descends to classes and is injective by `frameLoops_eq_iff`.
Indeed, the existence of a torsor morphism carrying one section to the other
is precisely the condition in `FramedTorsor.cls_eq_iff`. Surjectivity and
the inverse formula follow from `frameLoops_openSection`.

For multiplication, take any contracted product of two torsors. Compose
the pair of open sections with the contraction. By `frameLoops_apply` the
labels can be computed directly on each puncture, where the formula is
`discFrameClass_product`. To apply that result, extend the chosen coordinates
to all points of $X$ using `FamilyDisc.coordinate_nonempty` off the finite set.
Only the originally specified coordinates occur in the product formula.
Applying this formula to the contraction defining multiplication on framed
classes proves multiplicativity of the equivalence.
