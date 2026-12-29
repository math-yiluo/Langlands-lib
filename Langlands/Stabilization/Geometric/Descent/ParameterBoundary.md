# The connecting class of a central twist

Arthur, *A stable trace formula II. Global descent formulas*, §3, p. 31 and §6, p. 79, uses the subgroup of fixed central cosets with locally trivial connecting class. This module constructs the connecting homomorphism for `Parameter.twists` and proves the associated exact sequence on fixed points. With the notation of `ParameterLifts` and an injective equivariant map $f:A\to B$ of smooth discrete Galois modules, the sequence is
\[
0\longrightarrow A^\Gamma\longrightarrow B^\Gamma\longrightarrow K
\longrightarrow \ker^1(F,A)\longrightarrow\ker^1(F,B).
\]
Here $K$ is `twists f`, and the two fixed point groups are the kernels of the degree-zero coboundaries. Passing to the component groups of the complex fixed centres in the sequence on p. 79 requires an additional comparison of the identity components.

The rightmost arrow `Coefficient.shaMap` restricts the coefficient map on continuous cohomology. At every finite and real place it carries a local coboundary to the coboundary of the image, so it maps the absolute localization kernels to each other. `lifts_iff_mem_range` writes the image criterion using this map.

For a twist $k$ represented by $b$, `Relates` chooses an ambient cocycle $z$ mapping to $\partial b$ and records its class in the ambient localization kernel. Existence follows from the definition of the twist group. If two representatives differ by $f(d)$, their two cocycles differ by $\partial d$ by injectivity of the map on cocycles. The class is thus unique. Addition of representatives proves additivity of `connecting`.

`range_connecting` follows because a class is killed by the coefficient map exactly when the image of a representative cocycle is a coboundary. For `ker_connecting`, a coboundary in the ambient module permits subtracting an ambient point from the twist representative to make it fixed. Conversely a fixed representative has zero boundary. Finally `ker_fixedMap` and `fixedInclusion_injective` give exactness on the fixed points by reflecting a vanishing boundary through the coefficient inclusion.
