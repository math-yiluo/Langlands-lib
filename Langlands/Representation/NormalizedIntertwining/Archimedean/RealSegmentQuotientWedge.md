# Central nonvanishing on a translated segment quotient

`HighestStep.realSegmentQuotientWedge` proves `RealSegmentQuotientWedge` for an irreducible admissible real discrete series block of rank two with parameter induced from a complex character of exponent $e$ and positive integral weight $w$. Let $J$ be a segment quotient of the decreasing twists $a+k,\ldots,a$ of that block, with $n=2(k+1)$. Write
$$
u=e+a+w/2,\qquad v=e+a-w/2.
$$
Suppose a Harish-Chandra pair module $F$ realizes the dual of the $(k+1)$st exterior power of the standard module in ordinary matrix coordinates, with the Lie algebra action twisted by $c$ times the trace. This is the hypothesis `IsShiftedWedge`, which only specifies the Lie algebra action up to linear equivalence.

For any involution used for the paired coordinates, take the normalized character at the list of pairs
$$
(u-1+c+j,\ v+c+j),\qquad 0\le j\le k,
$$
listed in increasing order of $j$. Every central element of character value one acts nontrivially on $J\otimes F$. This is the support condition used in `RealSegmentFusionProjection`. It does not identify a direct summand.

## Derivation

The quotient map is a surjective pair map. Apply `realDecreasingFunctional` and reverse the twists. At index $i$ this gives $a+k-(k-i)=a+i$. Induction on the number of rank-two blocks computes the resulting position exponents, giving the interleaved strings starting at $u,v$ since $|w|=w$. This proves `segmentQuotient_functional`.

The strict inequality $\Re v<\Re u$ follows from $w>0$. Tensoring the coordinate equivalence in `IsShiftedWedge` on the left gives a surjection respecting each matrix unit by the tensor action formula. The lemma `NormalizedFunctional.interleaved_shift` then gives the translated functional. Finally `NormalizedFunctional.support` evaluates the center on this functional and proves the claimed nonvanishing.
