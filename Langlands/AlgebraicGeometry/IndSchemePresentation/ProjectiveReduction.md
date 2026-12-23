# Projective truncations in a scheme reduction

`ProjectiveReductionStatement` isolates the passage from projective
stages to projective truncations of the reduced affine Springer fibre
used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.4,
proof of Proposition 3.4.1, p. 43. This is a derived statement about
ind-scheme presentations over a field.

Suppose the stages $M_n$ are projective over the field and the
presentation admits a scheme reduction $X$ in the sense of `Reduction`.
Then $X$ is separated over the field. For each $n$ there is a reduced
projective scheme $Z$ with a surjective closed immersion $Z \to M_n$
and a closed immersion $Z \to X$. Thus $Z$ realizes the reduction of
$M_n$. The two maps give the same family in the presented functor on
every affine test, including rings with nilpotents.

The statement assumes the existence of the reduction as a scheme
locally of finite type. It does not assert that a quotient of $X$
exists or is projective.
