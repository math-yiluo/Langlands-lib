# Infinitesimal lifting of reductions on a curve

`Langlands.Ngo.Hitchin.bunReductionLifting` proves `BunReductionLiftingStatement`. For a smooth surjective homomorphism $i:J\to K$ of smooth affine groups on a proper smooth curve $X$ over a field $k$, let $Y=\operatorname{Spec} C\times_k X$ and $Y_0=\operatorname{Spec}(C/I)\times_k X$, with $I^2=0$. Given a $K$-torsor $Q$ on $Y$, a $J$-torsor $P_0$ on $Y_0$ and an $i$-equivariant map $a_0:P_0\to Q|_{Y_0}$, the proof constructs a $J$-torsor $P$ on $Y$, an $i$-equivariant map $a:P\to Q$, and an isomorphism $P_0\simeq P|_{Y_0}$ identifying the two maps to $Q$.

The argument implements the affine gluing approach to the deformation problem described in [the statement](BunReductionLifting.md). It uses left torsors. A transition $g(u,v)$ sends the frame at $v$ to the frame at $u$.

## Prescribing the reduction and the image

[Charts](ReductionLifting/Charts.md) and [InitialFrame](ReductionLifting/InitialFrame.md) produce a surjective étale chart $U\to Y$ with $U$ affine, a frame of $P_0$ over its reduction and a frame of $Q$ over $U$ lifting the image of the first frame. This uses standard étale chart lifting on affine opens, quasi-compactness to pass to a finite disjoint union and smoothness of the torsor projections.

The double overlap is affine by separatedness. [Preliminary](ReductionLifting/Preliminary.md) lifts the transition of the target frame along $i$, prescribing its value on the reduction by the frame of $P_0$. Smoothness of $i$ suffices for this step because the point on the reduction is given. The surjectivity hypothesis on $i$ is unused. The preliminary transition $e$ satisfies the cocycle law after applying $i$ and on the reduction.

## Affine correction

For a fixed reduction and a chosen lift, the lifts of a map into a smooth scheme form a module in coordinates based at that lift. [Combinations](ReductionLifting/Combinations.md) treats affine combinations in these coordinates. Pullback of points, composition with morphisms, and pairing preserve them. Thus the pointwise equations built from these operations are affine-linear, including those involving multiplication and inversion in the group schemes. No commutativity of the groups is needed.

[AffineEquation](ReductionLifting/AffineEquation.md), [SchemeEquation](ReductionLifting/SchemeEquation.md) and [AffineDescent](ReductionLifting/AffineDescent.md) show that existence of a solution with the prescribed reduction descends under faithfully flat extension on an affine base. Subtracting the constant term gives a linear map. The obstruction is a class in its cokernel. The lift modules commute with flat base change, and faithful flatness detects vanishing of the class.

On an affine part of the family, impose the cocycle law and preservation of the image simultaneously, using the product $J\times_X K$ as target. After pulling back by the cover there is an extra frame index $c$, so
$$
g(u,v)=e(u,c)e(v,c)^{-1}
$$
solves both equations and has the prescribed reduction. [Transitions](ReductionLifting/Transitions.md) descends solvability. For comparing solutions $g,h$ on an affine overlap, the equation is $x(u)h(u,v)=g(u,v)x(v)$. With preliminary comparison $e'$ one can take $x(u)=g(u,c)e'(c)h(u,c)^{-1}$ after the same base change. [Comparison](ReductionLifting/Comparison.md) applies the affine argument again.

## Gluing and descent

[CurveOpens](ReductionLifting/CurveOpens.md) proves that the intersection of an open with an affine open in $X$ is affine. It works on connected components, using that the complement of a nonempty open in each integral curve component is a finite set of closed points. The projection $Y\to X$ is affine, and properness gives quasi-compactness and separatedness. Thus [Refinements](ReductionLifting/Refinements.md) can use induction on compact opens of $X$, adding one affine open at a time. On an intersection, the product of the two refined charts is affine and faithfully flat over the intersection in $Y$. The comparison on this product supplies the mixed transition, and its inverse gives the reverse transition. [Overlap](ReductionLifting/Overlap.md), [Pieces](ReductionLifting/Pieces.md) and [Union](ReductionLifting/Union.md) verify all mixed cocycle identities and glue the transition on the disjoint union.

Finally [Realization](ReductionLifting/Realization.md) applies fppf cocycle descent to the corrected transition. Its prescribed image gives the map of frames into $Q$, and its prescribed reduction gives the frame comparison from $P_0$. [FrameMaps](ReductionLifting/FrameMaps.md) descends these maps by equivariance and proves their compatibility by testing on the reduced frame. [BundleMaps](ReductionLifting/BundleMaps.md) factors the comparison through the pullback of $P$ and uses invertibility of equivariant maps between torsors for the same group. The equality of the two composites on total spaces gives precisely the projection equation in the statement.
