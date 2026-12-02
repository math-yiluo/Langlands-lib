# Stabilizers and parahoric subgroups under admissible embeddings, proof

Lean module: `Langlands.Geometry.Building.Admissible.StabilizerProof`,
namespace `Langlands.Geometry.Building`.

## Statement

```
theorem Langlands.Geometry.Building.admissibleEmbeddingStabilizer :
    AdmissibleEmbeddingStabilizerStatement.{u}
```

The type is exactly the proposition `Langlands.Geometry.Building.AdmissibleEmbeddingStabilizerStatement`
of the module `Langlands.Geometry.Building.Admissible.StabilizerStatement`, at an arbitrary
universe `u`, with no further hypothesis. In words: let `𝔅` be a KP building assignment with
`𝔅.IsValid`, `F` a nonarchimedean local field and `e : G ⟶ H` a closed immersion of connected
reductive groups over `F`, with building data `B_G = 𝔅.buildingData F G hG`,
`B_H = 𝔅.buildingData F H hH` and parahoric data `P_G = (𝔅.datum F G hG).base`,
`P_H = (𝔅.datum F H hH).base`. For every `e`-admissible map `θ : B̃(G) → B̃(H)` and every
`z ∈ B̃(G)`:

1. `B_G.enlargedStabilizer z ≤ (B_H.enlargedStabilizer (θ z)).comap (rationalPoints.map e)`;
2. if `P_G.IsParahoricAt z.1 Q_G` and `P_H.IsParahoricAt (θ z).1 Q_H`, then
   `Q_G ≤ Q_H.comap (rationalPoints.map e)`.

## Proof

Write `G(F)^0` for `P_G.zeroSubgroup` (KP Definition 2.6.23) and `G(F)^1` for
`Plancherel.rationalCommonNormKernel G`.

**Part 1.** If `g · z = z`, the equivariance clause
`ValuationBuildingData.IsAdmissibleEnlargedMap.map_smul` gives
`e(g) · θ(z) = θ(g · z) = θ(z)`.

**Part 2.** Let `q ∈ Q_G`.

1. By `IsParahoricAt.mem_zeroSubgroup_and_smul_eq` (below), applied with KP Axiom 4.1.6 for
   `G` (`(h𝔅 F G hG).affineRootSystem.apartmentAxioms`), `q ∈ G(F)^0` and `q · z.1 = z.1`.
2. `G(F)^0 ⊆ G(F)^1` (`ZeroSubgroupDatum.zeroSubgroup_le_rationalCommonNormKernel`), so by
   `ValuationBuildingData.mem_enlargedStabilizer` the element `q` lies in the full stabilizer
   of `z`, and by part 1 `e(q)` lies in the full stabilizer of `θ z`; in particular
   `e(q) · (θ z).1 = (θ z).1`.
3. `e(q) ∈ H(F)^0` by `zeroSubgroup_le_comap_zeroSubgroup` (below).
4. By `IsParahoricAt.mem_of_mem_zeroSubgroup` (below), applied with KP Axiom 4.1.8 (2) for `H`
   (`(h𝔅 F H hH).rootGroupAction.zeroFixerGenerators`), `e(q) ∈ Q_H`.

The closed-immersion hypothesis `IsClosedSubgroup e` is not used: the argument works for every
homomorphism `e` of connected reductive groups and every `e`-equivariant map `θ`.

## Auxiliary declarations

All in the namespace `Langlands.Geometry.Building.ParahoricBuildingData`, for parahoric data
`P` of `G` (and `Q` of `H`) over a nonarchimedean local field `F`.

- `zeroSubgroup_eq_ker_reductiveKottwitzRational (hG : IsConnectedReductive G) :
  P.zeroSubgroup = (Kottwitz.reductiveKottwitzRational F G hG).ker`. This is
  `Kottwitz.zeroKernel` (KP Proposition 11.5.4, `G(F)^0 = ker κ_G`) applied to
  `P.zeroDatum`.
- `zeroSubgroup_normal_of_isConnectedReductive (hG : IsConnectedReductive G) :
  P.zeroSubgroup.Normal`, as the kernel of a homomorphism.
- `zeroSubgroup_le_comap_zeroSubgroup (hG) (hH) (e : G ⟶ H) :
  P.zeroSubgroup ≤ Q.zeroSubgroup.comap (rationalPoints.map e)`. Both subgroups are kernels of
  rational Kottwitz homomorphisms by the first item. For `g` with `κ_G(g) = 1`, the rational
  square `Kottwitz.rationalKottwitz_map_of_inputs` (KP Lemma 11.5.1, instantiated with
  `Kottwitz.reductiveKottwitzFunctoriality` and `Kottwitz.reductiveKottwitzDescent_assembled`)
  identifies the image of `κ_H(e(g))` in the inertia coinvariants `π₁(H)_I` with the image of
  `κ_G(g) = 1` under the induced map `π₁(G)_I → π₁(H)_I`, which is `0`. Since the inclusion
  of the residual invariants into `π₁(H)_I` is injective
  (`Kottwitz.reductiveInvariantInclusion_injective`), `κ_H(e(g)) = 1`.
- `IsParahoricAt.mem_zeroSubgroup_and_smul_eq (hP : P.SatisfiesApartmentAxioms) (hG)
  (hQ : P.IsParahoricAt y Q) (hq : q ∈ Q) : q ∈ P.zeroSubgroup ∧ q • y = y`. Write
  `Q = g P_x g⁻¹` with `y = g · x` and `q = g p g⁻¹` with `p ∈ P_x`. By
  `parahoric_le_zeroFixer` (which uses `P.SatisfiesApartmentAxioms`), `p ∈ G(F)^0` and `p`
  fixes the image of `x`; then `q ∈ G(F)^0` by normality and `q · (g · x) = g · p · x = g · x`.
- `IsParahoricAt.mem_of_mem_zeroSubgroup (hgen : P.HasZeroFixerGenerators) (hG)
  (hQ : P.IsParahoricAt y Q) (hr0 : r ∈ P.zeroSubgroup) (hry : r • y = y) : r ∈ Q`. Write
  `Q = h P_x h⁻¹` with `y = h · x`. The element `h⁻¹ r h` lies in `G(F)^0` by normality and
  fixes the image of `x`, so it lies in `P.zeroFixer {x}`. The singleton `{x}` is non-empty and
  bounded, so `HasZeroFixerGenerators.zeroFixer_le_parahoric` (KP Axiom 4.1.8 (2)) gives
  `h⁻¹ r h ∈ P_x`, hence `r = h (h⁻¹ r h) h⁻¹ ∈ Q`.

## Library results used

- `Kottwitz.zeroKernel` (module `Langlands.Geometry.Building.Kottwitz.ZeroKernelProof`).
- `Kottwitz.rationalKottwitz_map_of_inputs` (module
  `Langlands.Geometry.Building.Kottwitz.ZExtensionRationalKernelReduction`),
  `Kottwitz.reductiveKottwitzFunctoriality` (module
  `Langlands.Geometry.Building.Kottwitz.ReductiveFunctorialityProof`),
  `Kottwitz.reductiveKottwitzDescent_assembled` (module
  `Langlands.Geometry.Building.Kottwitz.ZExtensionKernelProof`) and
  `Kottwitz.reductiveInvariantInclusion_injective` (module
  `Langlands.Geometry.Building.Kottwitz.CharacterKernelReduction`).
- `ParahoricBuildingData.parahoric_le_zeroFixer` (module
  `Langlands.Geometry.Building.RootGroupZeroFixer`) and
  `ParahoricBuildingData.HasZeroFixerGenerators.zeroFixer_le_parahoric` (module
  `Langlands.Geometry.Building.ParahoricBuildingAxioms`).
- `ZeroSubgroupDatum.zeroSubgroup_le_rationalCommonNormKernel` (module
  `Langlands.Geometry.Building.KPZeroNormKernel`).
- `ValuationBuildingData.mem_enlargedStabilizer` (module
  `Langlands.Geometry.Building.KPEnlargedBuilding`) and
  `ValuationBuildingData.IsAdmissibleEnlargedMap.map_smul`
  (module `Langlands.Geometry.Building.Admissible.Maps`).

## Relation to the literature

The argument is the one indicated on the page of the statement: part 1 is the
`e`-equivariance of Definition 14.0.1, and part 2 follows from part 1 together with
`G(F)^0_x = G(F)^0 ∩ G(F)_x` and the functoriality of `G(F)^0`, which KP derive from the
Kottwitz homomorphism. In the Library, `G(F)^0` is defined by KP Definition 2.6.23, so the
proof first identifies it with the kernel of the rational Kottwitz homomorphism (KP
Proposition 11.5.4) and then uses the rational square of KP Lemma 11.5.1. The equality
`G(F)^0_x = G(F)^0 ∩ G(F)_x` enters through its two inclusions: `parahoric_le_zeroFixer` and
KP Axiom 4.1.8 (2).

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1
(printed p. 490), Definition 2.6.23, Axioms 4.1.6 and 4.1.8, Definition 7.4.1, Lemma 11.5.1
(printed pp. 429–430) and Proposition 11.5.4 (printed p. 431).
