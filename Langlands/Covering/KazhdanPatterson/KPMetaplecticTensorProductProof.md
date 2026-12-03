# Existence and uniqueness of the Kazhdan–Patterson metaplectic tensor product

`Langlands.KazhdanPatterson.kpMetaplecticTensorProduct` proves
`Langlands.KazhdanPatterson.KPMetaplecticTensorProductStatement` at universe `u`. For the
irreducible genuine smooth block representations in that statement, the prescribed ambient
central character is compatible exactly when a metaplectic tensor product exists. Any two
solutions are isomorphic in the genuine smooth category.

## Proof

`centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct` identifies the scalar action
on the full block tensor by comparing it with the action on the image of the nonzero
intertwiner. The commutation relation for the block tensor makes this a scalar action by
irreducibility of the external tensor of the whole-block representations.

`exists_isGenuineMetaplecticTensorProduct` takes an irreducible quotient of the determinant-power
tensor. Its smoothness, genuineness and compatibility follow from surjectivity of the quotient
map. Countable dimension gives scalar self-intertwiners. The Library's
`exists_irreducible_coveredLeviCoinduction` extends this quotient by the central character and
produces an irreducible genuine coinduction. Extension by zero composed with the quotient map
supplies the required nonzero intertwiner. This implements the restriction, extension and
induction construction of Mezo, with the selected factor represented as a quotient.
[Mezo, §4, pp. 88–92, Steps 1–4](https://doi.org/10.2140/pjm.2004.215.85)

`nonempty_iso_of_isGenuineMetaplecticTensorProduct` first obtains a nonzero intertwiner between
the determinant-power restrictions of the two solutions. They differ by a character trivial on
the determinant-power subgroup and on the ambient centre. The block-scalar commutator
characters exhaust the characters trivial on both subgroups. Each such character gives an
isomorphic twist by conjugation by the corresponding lift of a block scalar. This realizes the
twist comparison of Kaplan–Lapid–Zou using the specific commutator formula and finite abelian
duality. [Kaplan–Lapid–Zou, Lemma 4.3, Remark 4.4 and (4.8)](https://doi.org/10.1090/ert/659)

To specialize these results, the proof uses `hilbertNormResidue_localLaws` for nondegeneracy on
the unit power quotient and `hilbertNormResidue_mul_swap` for skew symmetry. The radical in
`Fˣ` is the group of `n`-th powers for either convention in the statement. The torus law for
the ambient cover is `steinbergKPCocycle_diagonal`. For a twisted block, the parameter-zero
torus law acquires the determinant pairing to the power `c`, giving `torusPairing H c`.
