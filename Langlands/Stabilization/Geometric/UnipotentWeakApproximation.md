# Weak approximation for unipotent groups in the local product

Let $F$ be a number field, $V$ a finite set of its places and $U$ a smooth
connected affine unipotent group over $F$. Then the diagonal map

$$U(F)\longrightarrow \prod_{v\in V} U(F_v)$$

has dense image. Here $U(F)$ consists of rational scheme points. Each coordinate
first identifies such a point with a coefficient point over $F$, then extends
coefficients to `AtPlace F v`. The product uses the topology of evaluation of
regular functions in the native topology of each completion. The set $V$ can
omit any number of archimedean places.

`UnipotentWeakApproximationStatement` is a derived result for use with
unipotent induction in Arthur, *A stable trace formula I*, §2, pp. 30–34.
An open set of radical parameters giving a prescribed local class then admits
a rational parameter. The statement makes no assertion of openness of any
particular locus. Its mathematical inputs are the splitting of unipotent groups
over perfect fields (`perfectFieldUnipotentSplit`), affine coordinates for a
split unipotent group (`splitUnipotentAffineSpaceStatement`) and scalar weak
approximation (`denseRange_numberFieldFiniteCompletionDiagonal`). The coordinate
argument also underlies `adelicUnipotentStrongApproximation` for the finite adeles.
