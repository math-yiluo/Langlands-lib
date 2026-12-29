# Lattice norms in towers of splitting fields

Let $E/F$ be a finite Galois extension inside $\overline F$ and let $X$ be an additive group with an action $A$ of $\Gamma=\operatorname{Gal}(\overline F/F)$. For each $s\in G=\operatorname{Gal}(E/F)$ fix a lift $\tilde s\in\Gamma$ via `liftNormal`. For a function $v:X\to C_E$ to the idèle classes, define
$$
 \operatorname{splitNorm}(v)(x) = \prod_{s\in G} s(v(A(\tilde s^{-1})x)).
$$
This operation is continuous in the product topologies and commutes with taking natural powers, by the corresponding facts for the automorphisms of $C_E$ and finite products. If $A$ is trivial on the subgroup fixing $E$, its value on a lift depends only on the restriction to $E$. Reindexing by left translation in $G$ then proves equivariance of the output for the absolute Galois action.

Suppose $L/F$ is a finite Galois extension containing $E$ and $A'$ is an action of $\operatorname{Gal}(L/F)$ inducing $A$. For a homomorphism $v:X\to C_L$, `upClass_latticeClassNorm` identifies the geometric image of `latticeClassNorm` at $L$ with the geometric image of `splitNorm` applied to $N_{L/E}\circ v$. This is the transitivity formula used to descend norm corrections in equivariant extension problems.

Indeed, write the elements of $\operatorname{Gal}(L/F)$ as $(\tilde s|_L)t$ with $t\in\operatorname{Gal}(L/E)$. Restriction to $E$ recovers $s$, hence the indexing map is injective and therefore bijective by multiplicativity of degrees. For fixed $s$, all inverse elements act on $X$ by $A(\tilde s^{-1})$. The product over $t$ is computed by `ideleClassNormGaloisProduct`, followed by the action of $\tilde s|_L$. Equivariance of class inclusion and `upClass_inclusion` now identify the two products in the geometric class group.
