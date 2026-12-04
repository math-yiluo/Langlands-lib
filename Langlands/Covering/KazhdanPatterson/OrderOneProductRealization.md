# Realizing metaplectic tensor products on the degree-one covered Levi

The module `Langlands.Covering.KazhdanPatterson.OrderOneProductRealization` works
in the cover of `GL_r(F)` by `rootsOfUnity 1 F`, which is the trivial group. It
proves four results about the metaplectic tensor criterion
`IsGenuineMetaplecticTensorProduct`. That criterion asks three things of `τ`: it
is irreducible, the ambient centre acts on it through `ω`, and a nonzero
intertwiner goes from the block power tensor into the restriction of `τ` to the
determinant-power subgroup.

## Declarations

- `exists_orderOneLeviCharacter`: an irreducible genuine smooth representation
  `τ` of the covered Levi `leviPreimage B σ` has a scalar character `ω` on the
  copy of the ambient centre `Subgroup.center σ.Extension`.
- `orderOneComparison`: a block comparison cochain
  (`NormalizedTwoCocycle.MapData`) with constant value one. It exists because
  the coefficient group is a subsingleton.
- `exists_orderOneLeviExtension`: let `T` be an irreducible genuine smooth
  representation of the determinant-power subgroup
  `coveredLeviPowerSubgroup B 1 σ`. Then there is an irreducible genuine
  representation `τ` of the covered Levi and a nonzero intertwiner from `T`
  into the restriction of `τ` to that subgroup.
- `orderOnePowerTensor_isIrreducible`: if every block `π i` is irreducible, so
  is the degree-one block power tensor `coveredLeviBlockPowerTensor`.
- `exists_orderOneMetaplecticTensor`: if every block is irreducible, there
  exist a comparison cochain `m`, a Levi representation `τ` and a character
  `ω` of the ambient centre such that `τ` is a metaplectic tensor product of
  the blocks for `m` and `ω`.
- `orderOneMetaplecticTensor_of_constituent`: let `τ` be a metaplectic tensor
  product for a character `χ`. Let `X` have central character `ω` and be an
  irreducible socle or an irreducible head of the normalized induction of `τ`.
  Then `τ` is also a metaplectic tensor product for `ω`.

## Proofs

**Central character.** The image of the ambient centre is central in the
covered Levi. The Levi is closed in the cover. The cover is locally compact
and, by `sigmaCompactSpace_localCover`, sigma compact, so the Levi is locally
compact and sigma compact as well. The central character theorem `Renard.Smooth.centralCharacter` then
gives a scalar character on the image of the ambient centre
(`coveredLeviAmbientCenter`). Composing with `coveredLeviAmbientCenterEquiv`
gives the character of `Subgroup.center σ.Extension`.

**Extension from the power subgroup.** In degree one every element of the
covered Levi lies in the determinant-power subgroup
(`mem_coveredLeviPowerSubgroup_one`). So inclusion into that subgroup is a
continuous group isomorphism `φ`. The representation `τ` is `T` composed with
`φ`, on the same vector space. It is genuine because the coefficient group is
trivial (`GenuineSmoothRep.property_of_subsingleton`). It is irreducible by
`CuspidalSupport.isIrreducible_comp_mulEquiv_iff`. Restricting `τ` back to the
subgroup gives `T` again, so the identity map is an intertwiner. It is nonzero
on any nonzero vector of the irreducible space.

The vector space of `τ` is the space of `T` itself. The module never identifies
the power tensor with a representation built on a different vector space.

**Irreducibility of the power tensor.** Let `ψ` be the isomorphism from the
ordinary Levi `B.Levi F` to the determinant-power subgroup. It inverts the
degree-one Levi isomorphism `orderOneLeviEquiv`. By
`orderOneBlockPowerTensor_action`, the action of the power tensor at `ψ b`
equals the action at `b` of the ordinary external tensor
`FiniteTensor.externalSmoothObject` of the transported blocks. The identity
linear map is therefore an equivalence between the power tensor composed with
`ψ` and the ordinary tensor. The ordinary tensor is irreducible by
`orderOneExternalTensor_isIrreducible` and `orderOneToLinear_isIrreducible_iff`.
Irreducibility then transfers by `isIrreducible_iff_of_equiv` and
`CuspidalSupport.isIrreducible_comp_mulEquiv_iff`.

**Existence of a tensor product.** Take the comparison `orderOneComparison`.
Applying the extension lemma to the irreducible power tensor gives `τ` and the
nonzero intertwiner. The central character lemma then gives `ω`. These are the
three clauses of the criterion.

**Changing the character through a constituent.**
`kpNormalizedInduction_hasCentralCharacter` shows that the normalized induction
of `τ` has central character `χ`. A socle embedding is injective and a head
quotient is surjective, so `X` also has central character `χ`. `X` is
irreducible, hence nonzero. At a nonzero vector the two scalar actions agree,
so `χ = ω`, and the original witness serves.

## Source

This specializes the tensor criterion and the normalized product of Kaplan,
Lapid and Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*,
equation (4.8) and §§5.1–5.2, to the cover of degree one. The retained journal
PDF is `kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`, PDF
pp. 26–29. [DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
