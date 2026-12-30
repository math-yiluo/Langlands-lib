# Angular projection of a matrix parameter

On the complex Weil group, `complexAngular` sends \(z\) to
\(z/\lVert z\rVert\). This continuous group homomorphism fixes the
unit circle, kills positive real scalars and commutes with complex
conjugation. On the real Weil group, `realAngular` applies the same
formula to the complex coordinate and preserves the coset. It fixes
\(j\). In the verification of the group law the projection commutes
with conjugation and fixes the factor \(-1\) in \(j^2\).

For a matrix parameter \(\varphi\), `Parameter.reindexWeil` composes
the cocycle with a continuous endomorphism preserving its diagram
character. The cocycle identity follows by substitution. Boundedness
passes to the new parameter because the image closure is a closed
subset of the original compact image closure.

For the split twist, `angularComplex` uses the trivial component and
`angularReal` uses the real component character. The complex projection
preserves every coordinate block on the unit circle. The real projection
preserves `realBlockSign`. In both cases the product of block
determinants `rootValue` for every lattice element is one on the
positive real scalars, embedded by `RealWeil.ofComplex` in the real
case. Indeed the projected group element is one there and each
coordinate block at one is the identity.

If the split twist fits the Levi and the split centre is the full
lattice, every coordinate block is multiplicative. Hence `rootValue`
is multiplicative. Writing \(r\) for the ordinary absolute value of
the complex coordinate, `complex_factorization` and `real_factorization`
express the original value at \(w\) as the product of its value at
\(r\) and the angular parameter's value at \(w\). In the real case
the positive scalar is embedded by `RealWeil.ofComplex` on the left.
The identity follows by multiplying the radius and the projected
element in the Weil group. It separates the compact torus data from
the radial factor without asserting that their spectral shifts agree.
