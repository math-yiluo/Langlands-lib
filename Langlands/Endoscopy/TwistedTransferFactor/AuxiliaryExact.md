# Exactness of the auxiliary relative quotient

`AuxiliaryExactStatement` takes two `AuxiliaryTorus` data with a common automorphism, derived cover and z-extension in characteristic zero. The forgetful map is surjective. A unique homomorphism inserts the kernel torus of the z-extension into the relative quotient of the pullbacks using either coordinate. It is injective and Galois-equivariant, and its image lies in the kernel of the forgetful map. This inclusion is equality if and only if `CompatibleCenters` holds.

Write $1\to Z_1\to H_1\xrightarrow{p}H\to1$ for the z-extension. The description `Inserts` of the map from $Z_1$ uses the pullback point with base coordinate $1$ and auxiliary coordinate given by the central inclusion of the argument. Its image in the quotient is the same whether the point is placed on the left or on the right with the other entry trivial.

The compatibility criterion tests pairs $(t,s)$ representing the identity of the original quotient $S$. Their norms must be inverses in $H$ and every lift to $H_1$ of the first norm must be central. This gives a criterion on the two norms for the short exact sequence of KS §4.4 in the geometric point model of `AuxiliaryQuotient`. Establishing this compatibility for norms from particular admissible embeddings is a separate matter.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 p. 42 for the sequence from the kernel torus to the relative pullback quotient and then to the original quotient.
