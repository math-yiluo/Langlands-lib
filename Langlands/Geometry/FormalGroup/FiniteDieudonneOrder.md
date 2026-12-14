# The order of a finite group scheme from its primitive module

Assume affine reconstruction over a perfect field $k$ of characteristic $p$. For a finite commutative group scheme $T$ of $p$-power exponent, `order_eq` gives its rank at every point of the base as $p$ raised to the length of its primitive covectors over $W(k)$.

An intertwiner of primitive modules specifies a homomorphism of coordinate algebras by evaluating at the identity algebra map and applying reconstruction. This is `coordinateHom`. Evaluation after composing with this homomorphism is restriction along the intertwiner, as seen on zeroth entries.

For a splitting of the primitive module by two such maps, apply the bijection on pairs of points to the inclusions into the tensor product of the two coordinate algebras. The resulting point specifies an algebra map to the tensor product. Its inverse is induced by the two coordinate homomorphisms. The composites are identities by testing on the two inclusions in one direction and restricting points in the other. Hence the coordinate dimensions multiply.

The Fitting decomposition and essential surjectivity supply a splitting of this form with nilpotent Frobenius on the first factor and nilpotent Verschiebung on the second. The two formulas from `FiniteDieudonneNilOrder` combine by additivity of length. The equivalence between global sections and Hopf coordinates identifies the rank at the stalk with the computed dimension.
