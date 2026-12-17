# The graph of a line character

Let $i:H\to G$ be a closed subgroup over an affine base $S=\operatorname{Spec} R$.
Suppose a finite matrix representation $\rho$ of $G$ has a coordinate vector
$v$ whose line has stabilizer $i(H)$ on every test scheme. Let
$\chi:H\to\mathbb G_m$ give the scalar by which $H$ acts on $v$.
`CharacterOrbit.exists_quotient` proves that the quotient of
$G\times_S\mathbb G_m$ by $(i,\chi)$ exists as a homogeneous quotient with
quasi-affine underlying scheme if $H$ is smooth and the product is smooth
and affine over $S$.

This is the character construction of Pappas and Rapoport, *Twisted loop
groups and their affine flag varieties*, Proposition 1.3. Projection to $G$
is separated, so the graph homomorphism is a closed immersion because its
composite with that projection is $i$. The orbit morphism into affine space is

$$(g,a)\longmapsto a^{-1}\rho(g)v.$$

The proof constructs it by giving the coordinates at the universal point.
On any test scheme, the images of $(g,a)$ and $(h,b)$ agree exactly when
$\rho(g^{-1}h)v=a^{-1}b v$. The line criterion puts $g^{-1}h$ in $i(H)$,
and evaluation at the distinguished coordinate recovers the character value
$a^{-1}b$. Conversely membership in the graph gives this equality. Thus the
fibres are the translates of the graph required by the quotient theorem
`RelativeHomogeneousQuotient.exists_quasiAffine_quotient_of_quasiAffine_map_kernel`.
