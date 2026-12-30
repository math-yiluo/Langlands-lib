# Universal evaluation and translated tangents

Let $M$ be an integral model over a domain $R$ with fraction field $K$,
let $D$ be its affine coordinate algebra and let $G$ be its generic group.
The internal comparison here allows one to evaluate generic regular
functions on both sections and tangent vectors of the model.

`universalPoint` is the point of $G$ over $K\otimes_R D$ obtained from
the right inclusion of $D$ by the affine coordinate equivalence and the
generic fibre isomorphism. Naturality of both equivalences shows that
evaluation by the extension of $y:D\to L$ to a $K$-algebra map recovers
the point whose model coordinates are $y$. For an integral section $s$,
`generic_section` uses the pullback description of its generic point to
identify these coordinates with the scalar extension of the coordinates
of $s$. This gives `eval_section`.

For a tangent $t:D\to R[\epsilon]/(\epsilon^2)$ over $s$, multiply its
point on the right by the inverse of the constant point of $s$. Reduction
then gives the identity, so this product defines a vector $W$ in the Lie
module of the model. Multiplying back gives `translated_tangent`. For an
affine generic group, `generic_tangent` identifies the coefficient
extension of $W$ with the point underlying its image under the model's
Lie map. Applying universal evaluation to the product expresses the
generic point of $t$ as this image times the constant generic point of
$s$ (`eval_tangent`). Finally, if $R$ is local and $W$ is a multiple by
$d$ in its maximal ideal, apply $\epsilon\mapsto d\epsilon$ to the
product. It fixes the constant factor and multiplies every first-order
coefficient by $d$, proving `small_translated_tangent`.
