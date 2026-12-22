# A torus with its full torsion of a fixed order

`torusTorsionObject T n` is the object $[T[n]\to T]$ with quotient map $[n]:T\to T$. This construction supplies common targets for comparison by naturality. The lemmas here are auxiliary consequences of the group scheme kernel and the geometric point description of a torus.

`latticeMap_mul` computes the map of cocharacters by base change of multiplication. `torusTorsion_ker` identifies the image of the kernel on points with the points killed by the corresponding power. For positive $n$, `torusTorsionObject_valid` uses the finiteness of torsion in groups of multiplicative type. Surjectivity on points follows by splitting over the separable closure $K$ in characteristic zero. Under the tensor description of $T(K)$, each pure tensor has an $n$-th part because its unit factor has an $n$-th root, and the property is preserved under sums.

`TorusObject.IsValid.exponent` obtains a positive exponent for the finite subgroup on all test schemes. The inclusion into a torus ensures commutativity. `torusTorsionObject_factor` uses the universal property of the scheme kernel to factor any morphism on a subgroup whose image is killed by $n$ on all test schemes.
