# Products of genuine representations along block shapes

Kaplan, Lapid and Zou define the Bernstein–Zelevinsky product of genuine representations
`πᵢ` of the covers of `GL_{rᵢ}(F)` at a genuine character `ω` of the centre of the cover of
`GL_r(F)` compatible with them as
`(π₁ × ⋯ × πₖ)_ω := i_β((π₁ ⊗ ⋯ ⊗ πₖ)_ω)`, the normalized parabolic induction along the
composition `β = (r₁, …, rₖ)` of the metaplectic tensor product (4.8) (§5.2, printed p. 1069).
This module names the property "is isomorphic to the normalized induction of a witness of
`IsGenuineMetaplecticTensorProduct`" for a block shape and records its elementary calculus.
It holds for any family of cocycles `K s` twisted by `determinantTwist H c`, so in particular
for the Kazhdan–Patterson covers.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Scope

A witness `τ` of `IsGenuineMetaplecticTensorProduct` for `π` and `ω` is an irreducible
genuine representation of the covered Levi subgroup on which the centre of the ambient cover
acts through `ω` and which receives a nonzero intertwiner from the tensor product of the
restrictions of the `π i` to the determinant-power subgroups.

- For irreducible factors `π i` and a character `ω` compatible with them, the source tensor
  product `(π₁ ⊗ ⋯ ⊗ πₖ)_ω` is irreducible (the bijection of irreducible classes after
  Remark 4.9, printed p. 1066) and is such a witness; the module `GenuineMetaplecticTensorProduct`
  and the uniqueness used in `nonempty_iso` below explain the identification. In this case
  `IsKPInducedProduct … π ω P` says exactly that `P ≅ (π₁ × ⋯ × πₖ)_ω`.
- For reducible factors the predicate is not the source's product, because the witness is
  always irreducible. In the split case `n = 1` with one block of size one, take the factor
  `1 ⊕ 1` and the trivial character. The source product is `1 ⊕ 1` (Remark 4.9 gives the
  trivial twist, and the parabolic subgroup is the whole group). The predicate holds for the
  trivial representation `1`, since the projection `1 ⊕ 1 → 1` is a nonzero intertwiner to
  an irreducible witness, and it fails for `1 ⊕ 1`, since induction along one block does not
  change the witness.

The lemmas with irreducibility hypotheses (`nonempty_iso`, `blockScalar`,
`exists_of_blockScalar`) are the ones that describe the source's product.

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, and `D s` gives it the topology of
a local split extension. `B` is a block shape of `r` with at least one block (`hB`), `π i` is
a genuine smooth representation of the cover of the `i`-th block, `ω` is a character of the
centre of the cover of rank `r`, and `P` is a genuine smooth representation of that cover.
The tensor witness predicate is `IsGenuineMetaplecticTensorProduct`, taken relative to a
comparison `m` (a `NormalizedTwoCocycle.MapData`) between the block cocycle
`blockLeviCocycle B (fun i => K (B.size i)) H c` and the cocycle of rank `r` along the Levi
embedding of `B`. Induction is `kpNormalizedInduction` along `B`.

## Declarations

In this list, "a product" means a representation satisfying `IsKPInducedProduct`.

- `IsKPInducedProduct hn hA K H c D ε B hB π ω P`: there are a comparison `m` and a genuine
  representation `τ` of the covered Levi subgroup of `B` such that
  `IsGenuineMetaplecticTensorProduct … m … π ω τ` holds (`τ` is irreducible, the centre of
  the cover of rank `r` acts on `τ` through `ω`, and some intertwiner from the tensor product
  of the restrictions of the `π i` to the determinant-power preimages into the restriction of
  `τ` to the determinant-power subgroup is nonzero), and the normalized induction of `τ`
  along `B` is isomorphic to `P`. See *Scope* for its relation to §5.2.

- `IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct`: the normalized induction of
  a witness of `IsGenuineMetaplecticTensorProduct` for `π` and `ω` satisfies the predicate.

- `IsKPInducedProduct.of_iso`: a representation isomorphic to a product is a product.

- `IsKPInducedProduct.of_shape_eq`: a product along `B` is a product along an equal shape
  `B'`, for the family `π'` heterogeneously equal to `π`.

- `IsKPInducedProduct.hasScalarCharacter`: the centre of the cover of rank `r` acts on a
  product through `ω`.

- `IsKPInducedProduct.of_factor_iso`: replacing each factor by an isomorphic one keeps a
  product a product (with the same `ω`).

- `IsKPInducedProduct.nonempty_iso`: two products of the same family of irreducible
  factors at the same `ω` are isomorphic. The hypotheses are `0 < r`, skew-symmetry of `H`,
  that `H a` is trivial exactly when `a` is an `n`-th power, and the Kazhdan–Patterson torus
  law `torusPairing H c` for every cocycle of the family on diagonal matrices.

- `IsKPInducedProduct.blockScalar`: for a product of irreducible factors and any comparison
  `m₀` with trivial cochain, `ω` is genuine and its value at the canonical lift of `a ^ n I`
  (`scalarPowerLift`) is the product over the blocks of `kpBlockScalar B π a i`, the scalar
  by which the lift of `a ^ n I` acts on `π i`. The hypotheses are those of `nonempty_iso`,
  with the torus law needed only in rank `r`.

- `IsKPInducedProduct.exists_of_blockScalar`: conversely, given a comparison `m` with
  trivial cochain and irreducible factors, every genuine `ω` whose values at the lifts of
  `a ^ n I` are these products of block scalars admits a product.

## Proofs

`of_iso` composes the isomorphism of the definition with the given one, and `of_shape_eq`
substitutes the equal shape and families. `hasScalarCharacter` is
`kpInduced_hasCentralCharacter`, which needs only that `ω` is the central character recorded
in the tensor predicate.

`of_factor_iso` uses that isomorphic representations are weakly equivalent
(`isKPWeaklyEquivalent_of_iso`, with the trivial twist) and that blockwise weak equivalence
keeps the tensor predicate for the same Levi representation and the same `ω`
(`IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences`). `nonempty_iso` is
`kpInduced_iso_of_weakBlockEquivalence` for the same family on both sides.

For `blockScalar`, the tensor predicate does not depend on the comparison
(`isGenuineMetaplecticTensorProduct_iff_of_comparison`), so `τ` is a witness relative
to `m₀`. Then the centre acts on the restricted block tensor through `ω` where it meets the
determinant-power subgroup
(`centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct`). For a comparison with
trivial cochain, `kpBlockTensor_compatible_iff_blockScalar` says this compatibility is the
same as the two conditions on `ω`. `exists_of_blockScalar` runs the same equivalence
backwards and applies `exists_isGenuineMetaplecticTensorProduct`, which builds a
witness of `IsGenuineMetaplecticTensorProduct` from compatibility.
