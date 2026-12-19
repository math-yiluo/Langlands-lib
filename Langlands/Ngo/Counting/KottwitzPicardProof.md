# Proof of the Kottwitz isomorphism for the completed neutral quotient

`kottwitzPicard` proves [the Kottwitz isomorphism for the completed
neutral quotient](KottwitzPicard.md), the local torus calculation behind
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemmas 3.9.4 and
8.2.4 (printed pp. 51 and 143).

The proof compares two surjections from $T(U)$. The first takes
the class in the completed Picard group of the neutral model. The second
is the geometric Kottwitz homomorphism. Surjectivity follows from
`unramifiedPicard` for the smooth connected model and
`torusKottwitzExistence` for the torus.

The first kernel consists of points integral for the neutral model over
$\mathcal O_U$. Base change of the relative component data preserves the
full model and its relative identity component. The bounded point
condition on the full model allows `torusNeutralKernel` to identify the
neutral integral subgroup with the second kernel after the change from
rational points of the base change to coefficient points.

`common_quotient` composes the two isomorphisms from the quotient by
this common kernel, reversing the first. The resulting isomorphism has
the prescribed formula on $T(U)$. To check equivariance, lift a Picard
class to $T(U)$, apply the Galois compatibility in `unramifiedPicard`,
then apply `torusKottwitzDescent`. The same lifting argument gives
uniqueness from the formula on unramified points alone.
