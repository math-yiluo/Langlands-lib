# Eigenvalues from a splitting field

Suppose $L$ splits a torus over $K$ and $f:L\to E$ is a $K$-embedding. Apply the split character space results from `TorusWeights` to the base change of a matrix representation to $L$. Naturality of the tangent and affine matrices identifies the matrices on the extended vector and point with entrywise scalar extension. Mapping entries once more by $f$ is the same as mapping them directly from $K$ to $E$.

Thus a geometric root is the image under $f$ of `tangentValue` or `pointValue` for some character over $L$. This step uses splitness alone and does not require a Galois extension.
