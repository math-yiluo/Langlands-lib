# Realizing Picard twists by modifications at a rational mark

Let $a$ and the mark $x$ be defined over $k$. Suppose the curve is separated over the base and the original commutative group is smooth and affine. Use a regular torus chart $L$ and a framed modification square $M$ with lifts $b,r$ at $x$, all over the given base or parameter. Let $p\colon D.Y\to A$ denote projection onto the cocharacter coinvariants for $m$. Suppose we have component coordinates $e$ identifying the unframed Picard components over $\bar k$ with $A$.

`MarkedCoordinates` specializes `ComputesMarkedClasses` to the geometric test and the lifts induced by $b,r$. It requires that on any such geometric square a modification with cocharacter values $y$ have class $e^{-1}(p(y))$. The results below derive geometric representatives and their Frobenius properties from this formula. They use the interpolation and gluing results for modifications of torsors in the Hitchin and group scheme modules.

## From the ground field to geometric generators

For a torsor $F$ over the parameter curve, `geometricFrame` first restricts $F$ to the geometric test curve. Its fibre at the lifted mark is nonempty by surjectivity of the torsor. Take a point above the closed point of $\operatorname{Spec}\bar k$ and then a rational representative of its connected component over the algebraically closed field. The framing equivalence turns the resulting section into a frame.

For every coefficient automorphism over $k$, `geometricFrameIso` identifies the unframed torsor of the conjugate with the original geometric torsor. Indeed the projection to the parameter curve is unchanged by the automorphism. The isomorphism is the composite restriction isomorphism followed by transport along that equality of projections.

`marked_representative` evaluates all cocharacters on the overlap unit of $M$. For a given $y$, glue the torsor with that transition over $k$ by `torsorModificationStatement`, using the identity inclusion into the affine group. The square and the transitions specialize together by `FramedModification.exists_test`. The torsor with its two local sections specializes by `isTestModification_reindex`. Applying the geometric marked formula proves that the resulting unframed class maps to $p(y)$. If $k$ is finite, use the whole lattice as a generating set and the preceding conjugation isomorphisms for geometric Frobenius. This proves `stableGenerators_of_mark` without a choice of a rational frame.

## Degree-zero representatives

Let $R$ represent the rigidified Picard functor and assume geometric connectedness of the marking group. For $l$ in the kernel of integral degree, `IsMarkedTwist` says that the image of a geometric point of the degree-zero group in the full group is the point of `geometricFrame` for such a modification, with $p(y)=l$ in $A$.

* `exists_markedTwist` lifts $l$ to a cocharacter by surjectivity and applies `marked_representative`. The degree of the resulting component vanishes. The image criterion `mem_degreeGroup` therefore supplies the required point.
* Over finite $k$, `twistIndex_of_markedTwist` identifies the Frobenius twist class of **any** such point with $l$ under the isomorphism of `PicardDegreeTwists`. Insert the given transition at $y$ into the family of transitions for all cocharacters. This preserves the character values at every index, so the same specialization and class calculation applies to the given torsor. The coordinate formulas for the twist index and the representing point finish the proof.
