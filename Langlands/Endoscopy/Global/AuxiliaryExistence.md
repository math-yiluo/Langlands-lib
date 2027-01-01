# From a compatible z-pair to auxiliary data with attached character

The construction concerns the auxiliary data of Arthur, *A stable trace
formula I*, §4, p. 58. The lifting argument uses the matrix form of
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §2.2, Lemma 2.2.A.

`hom_of_splitting` applies `zPairMatrix` to the pinning subgroup and splitting
torus. The character module of the new centre is finite free by
`zCentreLattice`, so the cohomological input may use both properties.
`Compatible` records the restriction of the dual inclusion to a pair of
maximal tori over the projection of the z-extension.

`inertia_lift` uses a lift of a local inertia element centralizing the old
dual group. The restriction identity for the z-pair homomorphism implies
that its image commutes with the included old dual group. On the new centre,
`ZPair.Hom.conj_new` identifies conjugation with the dual Galois action.
The local and global Weil projections commute with restriction along the
chosen closure map. Consequently the inverse inertia element acts trivially
on the character lattice under the fixed-point hypothesis, so the new centre
also commutes with the image of the lift. These subgroups generate the full
new dual group.

`realize` applies `auxiliaryDualModels` to extend the specified dual model
to every component. It uses the equality of closure maps to obtain the
local models. The embedding is the
z-pair map followed by subgroup inclusion. Injectivity follows from the
closed embedding assertion of `zPairMatrix`. Its restriction to maximal tori
follows from `Compatible` and the restriction identity. The character is
initially trivial. `QuasiSplitAuxiliary.exists_attached` applies the kernel
projection and the normalized pairing to replace it with the attached
character, leaving the embedding and all local choices unchanged.
At any finite place, `realize` transfers the four geometric conditions
from the family and obtains the final condition from `inertia_lift` when
the datum is unramified and inertia fixes the new character module.
