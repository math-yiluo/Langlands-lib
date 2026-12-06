# Signs of Chevalley root coordinates

The sign of a root coordinate acts by inversion on its coordinate-one point.
Inverting that point reverses and inverts its unique ordered opposite factors,
so it also inverts its canonical reflection representative. Transport by a
normalizer point carries the opposite pair to the pair for the conjugated
coordinate-one point. These facts give `reflectionRepresentative_eqOrInv` and
`reflectionRepresentative_conj_eqOrInv`.

The five parts of the signed conjugation argument are point inversion,
transport of opposite factors, uniqueness of the reflection representative for
the chosen point, composition of conjugations, and cancellation of inverse
conjugations. Thus pinned simple lifts act up to inversion on every Chevalley
system that refines the pinning. Conjugation up to inversion extends by subgroup
closure to every element of the Tits normalizer. Every root is the image of a
simple root under an explicit word of pinned lifts by
`SplitExistence.exists_weylWord_root`.

`IsChevalleySystem.changeSign` uses opposite-factor inversion to preserve the
opposite-root condition when the signs at opposite roots are changed together.
It uses the signed conjugation identities to preserve the reflection condition.
This is the sign calculation for the rational formulation of the Chevalley
conditions in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §2.9(b),
Remark 2.9.6, Fact 2.9.7, and Definition 2.9.8, printed p. 114 (PDF p. 145).
