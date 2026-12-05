# Powers of a refined block tensor and of a covered fine Levi representation

The setting is the family of Kazhdan–Patterson covers `G s` of `GL_s` built from cocycles
`K s` and the determinant twist `determinantTwist H c`. `B` is a block shape of `r`, `S` a
refinement of each block of `B`, and `C = B.flatten S` the flattened shape. `Mᵢ` is the covered
Levi of `S i` inside `G (B.size i)`, `M` is the product subgroup `Subgroup.pi Set.univ Mᵢ`, and
`Q` is the subgroup of tuples in `M` whose block coordinates lie in the determinant-power
preimages (`blockCoverPowerSubgroup`). `L` is the covered Levi `leviPreimage C σ` of the
flattened shape in `σ = G r`, and `Z = coveredLeviAmbientCenter C σ` is the trace on `L` of the
center of the ambient cover.

The module compares two representations of `Q`:

- the restriction to `Q` of the external tensor product `ρS` of genuine representations `τS i`
  of the `Mᵢ`;
- the pullback along `fineLeviPowerMap : Q →* L` of a genuine representation `τB` of `L`.

## Lifts to the covered fine Levi

`fineLeviPowerMap` is `refinedPowerToFineLevi` followed by the identification of the subgroup
`(leviPreimage C σ).subgroupOf (leviPreimage B σ)` with `leviPreimage C σ`. Its value is the
whole-block lift `blockCoverLift` (`fineLeviPowerMap_apply`, which holds by `rfl`).
`fineLeviLift` extends the same lift to all of `M`. `fineLeviLift_conj` restates
`blockCoverLift_conj`: conjugating a power tuple by `w ∈ M` corresponds to conjugating its image
by `fineLeviLift w`. `exists_fineLeviLift_inv_mul_mem` shows that every element of `L` is a lift
times an element of `Z`. An element `l ∈ L` projects to the flat Levi. Splitting that projection
along the refinement (`flattenedLeviProductEquiv`) and choosing sections blockwise gives `w ∈ M`
with the same projection, so `(fineLeviLift w)⁻¹ * l` is in the image of the coefficients, which is
central.

## A translate of an intertwiner along a homomorphism

The section `Translate` is generic. Let `P` be a normal subgroup of `Γ`, let `φ : P →* L`, and
let `lift : Γ → L` turn conjugation by `w` on `P` into conjugation by `lift w` on the image of
`φ`. For an intertwiner `T` from `ρ|_P` to `ρY ∘ φ`, `homTranslate` is the intertwiner
`ρY (lift w)⁻¹ ∘ T ∘ ρ w`. `exists_homTranslate_apply_ne_zero` shows that if `ρ` is irreducible,
`T ≠ 0` and `x ≠ 0`, then some translate does not vanish at `x`. The proof uses the
subrepresentation of vectors all of whose translates lie in `ker T`.

## The hypotheses of the coinduction comparison

From here on the section `Coinduction` fixes a shared setting: `n` is nonzero in `F`, `ε` is a
faithful character of the `n`-th roots of unity, `D s` is local splitting data for the cover
`G s` (it supplies the topologies of all covers), `m`, `mᵢ` and `m₀` are the comparison data
between the block cocycles of `B`, of each `S i` and of `C` and the ambient cocycles, and `τS i`
are genuine smooth representations of the `Mᵢ`. The hypotheses `hm`, `hmᵢ` and `hm₀` say that
the three comparison cochains are identically one.

- `coveredLeviPowerSubgroup_le_range_fineLeviPowerMap` assumes all comparison cochains are
  trivial. It shows that the image of `fineLeviPowerMap` contains the covered determinant-power
  subgroup of `L`, using `refinedPowerToFineLevi_flattenedPowerToRefinedPower`. With
  `coveredLeviPowerSubgroup_finiteIndex` this gives `finiteIndex_sup_range_fineLeviPowerMap`:
  `Z ⊔ φ(Q)` has finite index in `L`.
- `fineLeviPowerMap_ker_le` shows that `ker φ` acts trivially on `ρS`. A power tuple with trivial
  lift has coefficient coordinates (`kernel_coefficients` of `localAmbientPowerPresentation`), and
  by `external_scalar_product` it acts by the product of the genuine scalars, which is `1`.
- `isIrreducible_refinedExternal` shows that `ρS` is irreducible if every `τS i` is. It combines
  `FiniteTensor.isIrreducible_external` with Schur's lemma in countable dimension
  (`countableDimensionalSchur`, `Whittaker.MirabolicRigidity.rank_le_aleph0`). The second
  countability it needs comes from `localSplit_secondCountableTopology` and the finiteness of the
  `n`-th roots of unity.
- `finiteIndex_refinedPowerSubgroup`, `isSemisimpleRepresentation_refinedExternal_comp` and
  `finite_asModule_refinedExternal_comp` show that `ρS|_Q` is semisimple and finitely generated,
  by `FiniteIndexRestriction`.

## From the power tuples to a metaplectic tensor product

The section `Transfer` works in the shared setting above and takes four inputs: a family `α` of
genuine representations of the fine blocks, a representation `ρY` of `L`, maps `fᵢ` from the inner power tensors of the
nested families `nestedRankRep B S K H c ε D α i` to the restrictions of `τS i`, and an
intertwiner `T : ρS|_Q → ρY ∘ φ`.

- `refinedPowerTensorLinearMap` composes three maps: the regrouping
  `refinedBlockPowerTensorEquiv` from the flat power tensor `coveredLeviBlockPowerTensor C …`
  to the tensor product of the inner power tensors, the tensor product of the `fᵢ`, and `T`.
  `refinedPowerTensorLinearMap_action` and `refinedPowerTensorLinearMap_map` show that it
  intertwines the flat power tensor with `ρY` restricted to the covered power subgroup of `L`,
  when all comparison cochains are trivial. The proof follows `refinedJacquetPowerTensorMap`.
  `refinedPowerTensorMap` is the resulting intertwiner.
- `exists_refinedPowerTensorMap_ne_zero` assumes the `τS i` irreducible, each `fᵢ` nonzero and
  `T` nonzero, and produces a nonzero such intertwiner. A pure tensor of nonzero values of the
  `fᵢ` is nonzero, so some translate `homTranslate … T w` does not vanish at it. The intertwiner
  built from that translate is then nonzero at the corresponding pure tensor
  (`refinedPowerTensorLinearMap_symm_tprod`).
- `exists_intertwiningMap_metaplecticTensor_of_ne_zero` has these hypotheses:
  - the comparison cochains of `m`, `mᵢ` and `m₀` are identically one (`hm`, `hmᵢ`, `hm₀`);
  - every fine-block input `α k` is irreducible (`hα`);
  - `τB` is a metaplectic tensor product of `α` with central character `ω`
    (`IsGenuineMetaplecticTensorProduct`);
  - each `τS i` is a metaplectic tensor product of the corresponding nested family;
  - `ρY` is irreducible and `Z` acts on it through `coveredLeviCenterCharacter C σ ω`;
  - `T ≠ 0`;
  - the Kazhdan–Patterson torus law for every `G s`, `H` skew-symmetric with radical the
    `n`-th powers, and `0 < r`.

  The irreducibility of the `α k` is not a consequence of the metaplectic tensor product
  predicate, which only asks for an irreducible output and a nonzero map from the power tensor.
  Under these hypotheses the theorem gives a nonzero intertwiner `ρY → τB`. The proof has two
  steps. First, `Clifford.exists_intertwining_comp_subtype`, applied to the external tensor of
  `α`, which is irreducible because every `α k` is (`isIrreducible_blockCoverExternal`), compares the nonzero maps from the flat power tensor into `ρY` and into `τB`. This gives a
  nonzero intertwiner between their restrictions to the covered power subgroup. Second,
  `Clifford.exists_intertwining_of_restriction_symm` lifts it to `L`. The separating characters
  there are the block-scalar twists (`blockScalarTwist`), and `τB` is isomorphic to all its twists
  (`nonempty_equiv_twist_blockScalarTwist`). `ρY` itself need not be genuine.

## The comparison of powers

`exists_piRepresentation_equiv_metaplecticTensor_comp` applies
`Clifford.exists_piRepresentation_equiv_comp_of_descent` with the subgroup `Z`, the map
`φ = fineLeviPowerMap`, the lift `fineLeviLift` and the representation `ρS`. Its conclusion is
that for some `k` the product of `k` copies of `τB ∘ φ` is isomorphic to the product of
`[L : Z ⊔ φ(Q)]` copies of `ρS|_Q`. It works in the shared setting above and assumes the same
cover, comparison and fine-block hypotheses as `exists_intertwiningMap_metaplecticTensor_of_ne_zero`:
the comparison cochains of `m`, `mᵢ` and `m₀` are identically one, the torus law, skew-symmetry
and radical conditions on `H` and `0 < r` hold, every `α k` is irreducible, `τB` is a metaplectic
tensor product of `α` with central character `ω`, and each `τS i` is a metaplectic tensor product
of its nested family. In addition, one hypothesis of the descent theorem is kept as a hypothesis
here (`hcompat`): a power tuple whose image is central acts on `ρS` through the central character
of `τB`. The remaining hypotheses of the descent theorem are the results above, and its
hypothesis on irreducible representations `Y` of `L` is supplied by
`exists_intertwiningMap_metaplecticTensor_of_ne_zero`.

## Origin

Kaplan, Lapid and Zou prove associativity of products of genuine representations
(Proposition 5.2(4) of [KLZ]) from the associativity of the metaplectic tensor product
(Corollary 4.11 of [KLZ], a consequence of their Lemma 4.10 and Corollary 3.21). The present
module does not prove those statements. It is one step of a Clifford-theoretic comparison of the
metaplectic tensor product of the fine blocks with the refined Levi representations, made through
restrictions to determinant-power subgroups. That approach follows Mezo's construction of
metaplectic tensor products [Mezo, §4]. The particular statements and their proofs are internal to
the Library.

[KLZ]: E. Kaplan, E. Lapid, J. Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
(2023), 1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

[Mezo]: P. Mezo, *Metaplectic tensor products for irreducible representations*, Pacific J. Math.
215 (2004), 85–96, [doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85).
