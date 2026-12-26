# Identifying the compact models along a complex line

The specialization of the normalized intertwiner in AGIKMS v3,
Theorem 1.8.1 and §§1.7–1.8, uses sections of varying induced
representations. This module gives an algebraic way to use one section
space when testing the specialization on a complex line.

`LeviParabolic.FlatPicture` requires \(G=P K\) and flat extensions at
every parameter. The inducing representations have a common carrier.
The subgroup \(K\) is the one used for flatness. These arguments need
no compactness or openness assumption on \(K\) beyond the stated
factorization and extension hypotheses.

`move` transports a section by restricting to \(K\), then applying a
linear left inverse of restriction at the destination. Iwasawa
decomposition gives injectivity of restriction. A flat extension of the
input gives the same restriction at every parameter, so `move_flat`
computes the transported vector exactly. Transport in both directions
gives `fiber`, a linear equivalence from the fiber at zero to each fiber.
The image of every fixed vector is a flat section family.

`action` and `operator` transport the induced action and the intertwining
maps to the fibers at zero. `equivariant` expresses the intertwining
identity there. `RegularAction` asks that every fixed group element
applied to every fixed vector have a finite expansion with coefficients
analytic at zero.

`expansion` treats a meromorphic entry divided by a scalar meromorphic
at zero. It transports each flat section of the numerator to its fixed
value at zero. The entire common denominator is nonzero on a punctured
neighborhood by the identity theorem. The result is a finite expansion
in fixed vectors with meromorphic coefficients on that punctured
neighborhood. Inversion of the scalar uses the field convention
\(0^{-1}=0\). This statement alone gives no boundedness or regularity of
the normalized entry at zero.
