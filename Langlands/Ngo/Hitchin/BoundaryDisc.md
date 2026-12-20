# Exceptional labels on a coordinate disc

In the proof of Proposition 4.10.3 of Ngô, *Le lemme fondamental pour les
algèbres de Lie* (published version, pp. 72–73), the special fibre components
contribute relations in the neutral Picard group. This module constructs
representatives of those relations using loops on a coordinate disc.

Let $D$ be a `NeutralKernel.Support` for a commutative group scheme $K$ on
$X/k$, and $v$ a point of its exceptional set. A `D.Disc v` is a `FormalDisc`
over the identity of $\operatorname{Spec} k$ centred at $v$. Such discs exist
for a smooth curve locally of finite type over an algebraically closed field,
by applying `smoothCurveFormalDisc` to the rational point over $v$.

Suppose the curve is geometrically connected. The preimage of the exceptional
set on the disc consists of the closed point. Indeed, dimension one ensures
that the complement of $v$ is nonempty. Disc dominance applied to this open
shows that the disc does not map entirely to $v$. If its generic point mapped
to an exceptional point, closedness and specialization would force the whole
disc to map to that point, necessarily $v$. These are the only two points of
the spectrum of the discrete valuation ring. Injectivity of $k[[t]]\to k((t))$
then shows that the puncture misses the exceptional set. This gives the two
maps `toComplement` and `toDisc` from the overlap.

For a neutral inclusion $i:J\to K$, `loopPoint` interprets loops as points
on this overlap by the adjunction for base change. It respects both restriction
of sections and the map induced by $i$. The latter map on loops is bijective
because $i$ is an open immersion and every point off the support lifts.

Assume $k$ algebraically closed, $X$ locally of finite type, irreducible and
noetherian as a space, and $K$ smooth and affine over $X$. For each label
$c\in D.C(v)$, `Disc.realize` gives an integral $K$-section with reduction
label $c$, a $J$-loop mapping to its restriction, and a global $J$-torsor
with this transition and class `D.localBoundary h v (Additive.ofMul c)`.
Completeness gives the Henselian property of $k[[t]]$. Smooth lifting and
surjectivity of the component projection yield the section. The loop is
determined by its image under $i$, so the transition supplied by
`exists_reduction_modification` agrees with the specified lift. The result
concerns these boundary representatives and does not compute the components
of the neutral Picard stack.
