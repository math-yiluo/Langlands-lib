# Scheme representability of smooth separated group spaces over a DVR

`discreteValuationGroupSpaceScheme` proves
`DiscreteValuationGroupSpaceSchemeStatement`. A separated fppf group
algebraic space over a discrete valuation ring with a smooth quasi-compact
étale surjective scheme atlas has an actual representing scheme over the
same base. Its structure morphism is smooth, separated and quasi-compact.
The rings and schemes lie in universe `u`, and the point presheaf of groups
has values in `GrpCat.{u + 1}`.

The proof chooses a faithfully flat Henselian DVR extension with
algebraically closed residue field from a maximal subalgebra preserving
a uniformizer. Over this extension, choose an affine smooth atlas.
The atlas has a generic point of the special fibre at which the local
ring has Krull dimension at most one. A proper Chow cover is finite on
an affine atlas neighbourhood of that point. Its restriction to the
sheafified image of the neighbourhood is a finite surjection from a
scheme in which finite sets have affine neighbourhoods. Finite-surjective
descent gives a scheme open that meets the special fibre.

Henselian lifting and left translation of the scheme open give chart
lifts at the closed points of the special fibre of the atlas. These
charts cover the special fibre by the Jacobson property. For the generic
fibre, the smooth group-space theorem over fields gives its representing
scheme, which maps as an open chart into the original space over the
Henselian base. The point-lifted chart criterion glues the representation
on this base. Smoothness, separatedness and quasi-compactness follow from
the smooth quasi-compact atlas and the represented closed diagonal.

The original presheaf of groups induces the group law on the representing
scheme and its actual Čech descent datum. `dvrSmoothGroupSchemeDescent`
produces the smooth separated quasi-compact group scheme over the original
DVR. Its atlas presentation has the same sectionwise kernel as the
original algebraic-space atlas, so the fppf quotient comparison gives
the final representation.

The target is the discrete valuation ring case of Bosch, Lütkebohmert
and Raynaud, *Néron Models* (1990), §6.6, Corollary 3, printed p. 164,
PDF p. 171. The retained source
`bosch-lutkebohmert-raynaud-1990-neron-models` has SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
The schematic-locus step corresponds to Raynaud, *Spécialisation du foncteur
de Picard* (1970), Lemme 3.3.2 and the following argument, printed pp. 41–42,
PDF pp. 16–17. The retained source `raynaud-1970-specialisation-picard`
has SHA-256 `fdba4b96e9f3fa3eeb158868217b95ffd4172f128148a70013115666cf04cf92`.
The formal schematic-neighbourhood argument uses the weak Chow construction
and finiteness in codimension one.
[Stacks Project, Lemma 72.9.3 (0ADD)](https://stacks.math.columbia.edu/tag/0ADD)
