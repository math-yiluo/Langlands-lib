# Normalization of the restricted torsor trace

`OpenTorsorNormalizationStatement` concerns a finite étale surjection
$f:Y\to X$ with a finite Galois action by isomorphisms, over an algebraically
closed field of positive characteristic different from $\ell$. Let $j:Z\to Y$
be an open immersion. Suppose the fibre of $jf$ (in diagrammatic order)
over the image of $z$ is the single rational point $z$ as a scheme and the
stabilizer of $j(z)$ is trivial. On a bounded constructible complex $M$,
restrict the mate of the Galois trace along $j$, pull back to $z$ and apply
the point-fibre counit. The resulting map from $z^*j^*f^*M$ to
$(f\circ j\circ z)^*M$ is the composite of the inverse composition
isomorphisms, with no numerical factor.

`openTorsorNormalization` proves this by forming the entire fibre of $f$.
Its structure map is finite by base change. The lift of $j(z)$ to this
fibre is an open immersion by cancellation of pullback squares and base
change of $j$. For any such pair of squares, `openGaloisTrace_normalization`
uses `openRestrictedMate_pointFibre` and `openRestrictedTrace_include_point`
to express the counit as inclusion of that point, inverse base change and
the pulled-back trace, preceded by the square comparison.
`galoisTrace_on_sheet` computes the last three maps. Expanding the square
comparison and cancelling composition isomorphisms leaves the asserted
map by associativity of ordinary pullback.
