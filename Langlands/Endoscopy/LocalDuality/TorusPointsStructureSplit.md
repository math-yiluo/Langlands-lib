# Transport of maximal torus structure to coefficient points

`Langlands.Endoscopy.LocalDuality.torusPointsStructureSplit` proves
`TorusPointsStructureSplitStatement`. This is the passage from geometric
structure to the abstract groups in Serre, *Galois Cohomology*, III.4.3,
proof of Theorem 4. It takes the four geometric results as hypotheses.

Cartier's theorem gives smoothness over the characteristic zero field $F$.
The separable closure $K$ is algebraically closed, so the hypotheses apply
to the base change $H = G_K$. Write $e$ for `baseChangeCoeffEquiv`, the
multiplicative equivalence from rational points of $H$ to $G(K)$. The image
under $e$ of $I = H^0(K)$ is normal and stable under coefficient automorphisms
by `rationalConjugate_mem_rationalIdentitySubgroup` and compatibility of $e$
with conjugation of coefficients.

For a maximal torus inclusion $j$, identify the given subgroup $T$ with the
image under $e$ of the range $R$ of $j$ on rational points. The conjugacy
hypothesis first places $R$ in $I$ and then supplies conjugators in $I$ for
any two maximal tori. Their images under $e$ give the desired conjugators.
Commutativity follows from that of the source torus. Map the unipotent
factor of the Cartan decomposition by $e$. Surjectivity lets us pull any
point back to check commutation and factorization. Injectivity preserves
triviality of the intersection. The restriction to this factor is an
isomorphism onto its image, preserving nilpotence and intertwining the
power maps.

For the index assertion, `TorusPoints.finite_index` maps the finite relative
index of the centralizer in the normalizer through $e$. The normalizer maps
onto the normalizer of $T$, and the centralizer maps into the centralizer
of $T$. Enlarging this image to the centralizer preserves finite index.
Intersecting with $e(I)$ also preserves finite relative index since the
rational component quotient is finite.

Finally, positive roots in the torus map to roots in $T$. The closed
immersion $j$ is injective on rational points, so any point mapping to an
$n$-torsion point already has $n$-th power one. Thus the $n$-torsion in $T$
lies in the image of the finite $n$-torsion set on the torus.
