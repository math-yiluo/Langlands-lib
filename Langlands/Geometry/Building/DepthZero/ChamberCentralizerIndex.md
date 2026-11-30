# The finite reductive quotient at a chamber as an index in `Z(F)^0`

Module `Langlands.Geometry.Building.DepthZero.ChamberCentralizerIndex`, namespaces
`Langlands.Cohomology` and `Langlands.Geometry.Building.KPBuildingDatum`.

## Content

Let `D` be KP building data (`KPBuildingDatum G`) of an affine group scheme `G` over a
nonarchimedean local field `F` with residue field `𝓀 = 𝓀[F]` of characteristic `p`, satisfying
the group axioms (`D.SatisfiesGroupAxioms`). Let `S` be its maximal split torus,
`j : Z → G` the centralizer of `S`, and `Z(F)^0 = D.base.centralizerZero` the subgroup of KP
Definition 2.6.23(2). For a chamber `C`, `Ḡ_C(𝓀) = D.reductiveQuotientPoints C` is the group of
`𝓀`-points of the finite reductive quotient at `C` (KP Axiom 4.1.22).

The module reduces `#Ḡ_C(𝓀)` to an index inside `Z(F)^0`: there is a subgroup `N ≤ Z(F)` with

```text
#Ḡ_C(𝓀) = [Z(F)^0 : Z(F)^0 ∩ N],   p ∤ [Z(F)^0 : Z(F)^0 ∩ N],
```

and `N` has no nontrivial element whose order is prime to `p`. In Lean the index is
`N.relIndex D.base.centralizerZero`. Here `N = j⁻¹(P⁺)` for the positive subgroup `P⁺` of an
apartment chamber conjugate to `C`.

### Mathematical origin

For Kaletha–Prasad's models (KP, *Bruhat–Tits theory: a new approach*), at a chamber `C` of the
standard apartment the parahoric subgroup is `P_C = P_{C,0+} · Z(F)^0`, by the Iwahori
decomposition of KP Axiom 4.1.16. The reduction `P_C → Ḡ_C(𝓀)` is surjective with kernel the
pro-`p` group `P_{C,0+}` (KP Axiom 4.1.22). So `Ḡ_C(𝓀) ≅ Z(F)^0 / (Z(F)^0 ∩ P_{C,0+})`. The
index is prime to `p` because `P_{C,0+}` is a maximal pro-`p` subgroup of `G(F)^0`
(cf. KP Proposition 13.5.2): the trivial subgroup is a Sylow `p`-subgroup of `Ḡ_C(𝓀)`. An
element of `Z(F)` that `j` maps into the pro-`p` group `P_{C,0+}` cannot have nontrivial order
prime to `p`, since `j` is injective on points.

## Declarations

### `Langlands.Cohomology.IsProPSubgroup.eq_one_of_pow_eq_one`

Let `X` be a Hausdorff topological group and `H` a pro-`p` subgroup (`IsProPSubgroup p H`). If
`x ∈ H`, `m` is coprime to `p` and `x ^ m = 1`, then `x = 1`.

### `not_dvd_card_reductiveQuotientPoints_chamber`

Under the group axioms, for a chamber `C`, `¬ ringChar 𝓀[F] ∣ Nat.card (D.reductiveQuotientPoints C)`.

### `relIndex_chamberFacet_eq_relIndex_centralizerZero`

Under the group axioms, for an apartment chamber `Ca` (`AffineRootSystem.IsChamber
D.base.affineRoots Ca`) with building facet `C₀ = ParahoricBuildingData.chamberFacet
hCa.isFacet`, the index of the positive subgroup `facetPositiveSubgroup D C₀` in the fixer
`facetZeroFixer D C₀` equals the index in `Z(F)^0` of the preimage
`(facetPositiveSubgroup D C₀).comap (rationalPoints.map D.base.centralizer.j)`.

### `exists_card_reductiveQuotientPoints_chamber_eq_relIndex`

Under the group axioms, for a chamber `C` there is an apartment chamber `Ca` with
`Nat.card (D.reductiveQuotientPoints C)` equal to the index in `Z(F)^0` of the preimage under
`j` of the positive subgroup of `chamberFacet hCa.isFacet`.

### `exists_card_reductiveQuotientPoints_chamber_eq_relIndex_of_noTorsion`

Under the group axioms, for a chamber `C` there is `N : Subgroup (rationalPoints
D.base.centralizer.Z)` such that

- `Nat.card (D.reductiveQuotientPoints C) = N.relIndex D.base.centralizerZero`;
- `¬ ringChar 𝓀[F] ∣ N.relIndex D.base.centralizerZero`;
- `∀ z ∈ N, ∀ m : ℕ, m.Coprime (ringChar 𝓀[F]) → z ^ m = 1 → z = 1`.

## Proofs

- `IsProPSubgroup.eq_one_of_pow_eq_one`. `H` is compact and totally disconnected. If `x ≠ 1`,
  `ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one` gives an open normal subgroup
  `N` of `H` avoiding `x`. The quotient `H ⧸ N` is a finite `p`-group, so the order of the image
  of `x` divides `m` and is a power of `p`, hence is `1`. Then `x ∈ N`, a contradiction.
- `not_dvd_card_reductiveQuotientPoints_chamber`. The positive subgroup of `C` is pro-`p`
  (`isProP_facetPositiveSubgroup`) and maximal among pro-`p` subgroups
  (`facetPositive_maximal_iff_isChamber`), so `facetReductionSylow` gives a Sylow
  `p`-subgroup of `Ḡ_C(𝓀)`, the image of the positive subgroup (`facetReductionSylow_toSubgroup`).
  This image is trivial: the kernel of `D.parahoricReduction C` is `D.parahoricRadical C`
  (`ker_parahoricReduction`), which contains the positive subgroup. A Sylow subgroup has index
  prime to `p` (`Sylow.not_dvd_index`), and the index of `⊥` is the order.
- `relIndex_chamberFacet_eq_relIndex_centralizerZero`. With a generic cocharacter `ν`
  (`exists_genericCocharacter_eval_nonneg`), the zero stabilizer of the chamber is its fixer
  (`zeroStabilizer_eq_chamberFacetZeroFixer`), which contains `j(Z(F)^0)` by the Iwahori
  decomposition (`map_centralizerZero_le`). Every element of the fixer is a positive-subgroup
  element times `j(z)` with `z ∈ Z(F)^0` (`exists_chamber_positive_mul_centralizerZero`, with the
  pro-`p` unipotent factors `isProP_chamber_unipotent_factor`). The index comparison is
  `relIndex_eq_relIndex_of_forall_exists`, after `Subgroup.relIndex_comap`.
- `exists_card_reductiveQuotientPoints_chamber_eq_relIndex`. A chamber is `g · Ca` for an
  apartment chamber `Ca`. Then `card_reductiveQuotientPoints_eq_relIndex` gives `#Ḡ_C(𝓀) =
  [P_C : P_{C,0+}]`. The fixer and positive subgroup of `g · Ca` are the `g`-conjugates of those
  of `Ca` (`facetZeroFixer_translateFacet`, `facetPositiveSubgroup_translateFacet`), and
  conjugation preserves indices (`relIndex_conjugateSubgroup`). The previous lemma finishes.
- `exists_card_reductiveQuotientPoints_chamber_eq_relIndex_of_noTorsion`. Take `N` the preimage
  from the previous lemma; its index is prime to `p` by `not_dvd_card_reductiveQuotientPoints_chamber`.
  If `z ∈ N` and `z ^ m = 1` with `m` prime to `p`, then `j(z)` lies in the pro-`p` positive
  subgroup and `j(z) ^ m = 1`, so `j(z) = 1` by `IsProPSubgroup.eq_one_of_pow_eq_one`. Since `j`
  is a monomorphism (`D.base.centralizer.isRepresentedBy`), `z = 1`.
