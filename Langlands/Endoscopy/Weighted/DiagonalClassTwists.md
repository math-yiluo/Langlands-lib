# Original Levi coroots and refined characters

Let $U$ be a finite diagonal lift and $M$ the root set of the original Levi.
For a chart whose action lies in the global monodromy image, assume the
local Levi is quasi-split. Then `localClass_lift` shows that each transported
rational class admits an integral lift in the span of the coroots indexed
by $M$. Indeed the ordinary kernel theorem and `isOrdinaryIndex` give such
a lift of the local invariant. Transport projects the same cocharacter to
the global coinvariants. The image of the span is the span of the images,
so `localClass_mem` places the transported class in `fineRelations M`.

For a refinement of a Levi cut, `refinedCharacter` multiplies the inverse
inducing character by the inverse of the twist character. When the refining
subgroup lies in the global neutral subgroup, a representative $t$ of the
refined parameter gives the value $t^{-1}(y)$ on the projection of each
cocharacter $y$ of degree zero. This is the inverse of the evaluation
formula `twistCharacter_apply`.

Every twist character belongs to the image of the fixed original Levi
centre. The annihilator description `mem_originalFine_range` implies
`twistCharacter_trivial` on `fineRelations M`. Consequently the refined
character agrees there with `classCharacter`, independently of the twist.
