# The generic monodromy and the nearby stalk at the origin through the generic fibre

Module `Langlands.Correspondence.Laumon.FiniteTargetOriginGenericSections`. It imports
`FieldSectionsMonodromyNatural`, `TraitNearbySectionsNatural`, `InfiniteFourierTargetMonodromy`,
`PointUnitScalarProof` and `LocalFourierFiniteTargetPhaseInputs`. Together with
`FiniteTargetOriginMonodromyProof` it proves `FiniteTargetOriginMonodromyStatement`.

## Mathematical content

Let `k` be a field, `ℓ` a prime, `M` a bounded constructible complex on the affine line and
`B = M|_{S₀}` its restriction to the henselian trait `S₀` at the origin
(`finiteTargetTraitComplex ℓ 0 M`). By SGA 7 XIII (2.1.4), the stalk at the geometric special
point of the nearby cycles of `B` on the identity chart of `S₀` is the stalk of `B` at the
geometric generic point, with its Galois action; Laumon 1987, (2.3.2), reads the generic
monodromy of `𝓗ⁿ M` at the origin in this way. The module writes both sides through the group
`FiniteTargetGenericSections ℓ M n` of morphisms `Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic
fibre of the identity chart:

- `finiteTargetGenericMonodromyHom` to the field monodromy of `(𝓗ⁿ M)|η₀`: the composite of
  `genericToStrictGenericHom` (from the geometric generic fibre to `Spec Ω_s`) and
  `fieldBaseChangeMonodromyHom` along `puncturedEndToLine k .zero`, with the isomorphism
  `finiteTargetEndHomologyIso` from `Hⁿ` of the restriction of `M` to the punctured trait to the
  module object of `(𝓗ⁿ M)|η₀`;
- `finiteTargetGenericStalkHom` to degree `n` of the nearby stalk at `finiteFourierTargetPoint k`:
  `genericToNearbyStalkHom` followed by the inverse of `pointSectionsHomEquiv`.

Both are bijective (`bijective_finiteTargetGenericMonodromyHom`, and
`bijective_finiteTargetGenericStalkHom` over a finite field), additive and compatible with the
multiplication `finiteTargetGenericSmul c` (precomposition with the multiplication by `c ∈ ℚ̄_ℓ`).
`finiteTargetMonodromyEquiv` is the resulting `ℚ̄_ℓ`-linear isomorphism
`linearEquivOfBijectivePair`, from the field monodromy to the nearby stalk. Both maps carry the
arithmetic action `finiteTargetGenericAction σ` (restriction along the automorphism of the
geometric generic fibre followed by `traitNearbyGenericTransport`) to the actions of `σ` on the
two sides, so `finiteTargetMonodromyEquiv` is a stalk identification
(`isLocalFourierStalkIdentification_finiteTargetMonodromyEquiv`).

A morphism `g : M ⟶ M'` acts on the morphisms on the geometric generic fibre by composition with
`Lε^* (g|_{S₀})^nr` (`finiteTargetGenericMap`), and `finiteTargetGenericMonodromyHom` carries it
to the stalk map of `(𝓗ⁿ g)|η₀` (`finiteTargetGenericMonodromyHom_comp_map`). The corresponding
statement for the nearby stalk and the final theorem are in `FiniteTargetOriginMonodromyProof`.

## Declarations

- `linearEquivOfBijectivePair_natural`: for two pairs of bijective parametrizations
  `Ψ : H → V`, `Φ : H → N` and `Ψ' : H' → V'`, `Φ' : H' → N'`, maps `ρ : V → V'` and
  `α : N → N'` that correspond to a common map `A : H → H'` (`Ψ' ∘ A = ρ ∘ Ψ`,
  `Φ' ∘ A = α ∘ Φ`) are intertwined by the linear equivalences `linearEquivOfBijectivePair`.
  Proof: write `v = Ψ w` and apply `linearEquivOfBijectivePair_apply` twice.
- `puncturedEndToTrait_zero_comp_finiteFourierTargetTrait`: the punctured trait at the origin
  maps to the line through the henselian trait `S₀`. The two ring maps from the polynomial ring
  agree on constants and on the variable.
- `specFieldMap_comp_puncturedEndToLine_zero`: the geometric generic point of the line at the
  origin factors as `fourierStrictGenericPoint k ≫ fourierStrictTargetMap b₀`, where
  `b₀ = finiteFourierTargetTrait k k 0`.
- `finiteTargetEndHomologyIso` and `finiteTargetEndHomologyIso_naturality`: the isomorphism
  `homologyUpperStarAdicIso` along `puncturedEndToLine k .zero` for the cohomology sheaf
  `curveCohomologySheaf ℓ _ M n`, with the counit of the equivalence `adicSheafEquivCondensedMod`,
  and its naturality in `M` from `homologyUpperStarAdicIso_naturality`.
- `FiniteTargetGenericSections`, `finiteTargetGenericSmul`, `finiteTargetGenericAction`,
  `finiteTargetGenericMonodromyHom`, `finiteTargetGenericStalkHom`: as above.
- `bijective_finiteTargetGenericMonodromyHom`, `bijective_finiteTargetGenericStalkHom`: from
  `bijective_genericToStrictGenericHom`, `bijective_fieldBaseChangeMonodromyHom`,
  `bijective_genericToNearbyStalkHom` and the bijectivity of `pointSectionsHomEquiv`.
- `finiteTargetGenericMonodromyHom_add`, `finiteTargetGenericStalkHom_add`,
  `finiteTargetGenericMonodromyHom_smul`, `finiteTargetGenericStalkHom_smul`: from the additivity
  and scalar compatibility of the component maps.
- `finiteTargetGenericMonodromyHom_action`: from `genericToStrictGenericHom_action` and
  `fieldBaseChangeMonodromyHom_fieldMonodromy`; `finiteTargetGenericStalkHom_action`: from
  `pointSectionsHomEquiv_symm_genericToNearbyStalkHom_action` at the point
  `finiteFourierTargetPoint k`, with residue automorphism `strictResidueGalois σ`.
- `finiteTargetMonodromyEquiv`, `isLocalFourierStalkIdentification_finiteTargetMonodromyEquiv`:
  the isomorphism and its equivariance, from `linearEquivOfBijectivePair_intertwine`.
- `finiteTargetGenericMap` and `finiteTargetGenericMonodromyHom_comp_map`: from
  `genericToStrictGenericHom_comp_map`, `fieldBaseChangeMonodromyHom_comp_map` and
  `finiteTargetEndHomologyIso_naturality`.

Several proofs end with the tactic `exact_opaque` (module `Langlands.Tactic.ExactOpaque`). It
compares the term built from the component lemmas with the goal while the derived-functor
comparisons `pullbackSquareComparison`, `derivedUpperStarLowerStarAdjunction`,
`leftDerivedUpperStarCompOfEq` and the component maps are abstracted, so that the comparison
does not unfold derived functors.

## References

- P. Deligne, *Le formalisme des cycles évanescents*, in *Groupes de monodromie en géométrie
  algébrique (SGA 7 II)*, LNM 340 (1973), Exposé XIII, (2.1.4), printed p. 100.
- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.3.2), printed p. 159.
