# The constructed Moy–Prasad Lie lattices descend to the reduced building (KP 13.3.4): proof

Module `Langlands.Geometry.Building.KPMoyPrasadLieAdjointCompatibleProof`.

## Result

`Langlands.Geometry.Building.lieFiltrationData_isAdjointCompatible`: for
`P : ParahoricBuildingData G` over a nonarchimedean local field `F` and a proof
`hP : P.SatisfiesApartmentAxioms`, the Lie filtration data

```
P.lieFiltrationData centralizerModel affineRootGroupModel minimalCongruentOrder hP
```

satisfies `IsAdjointCompatible` (module `Langlands.Geometry.Building.KPLieFiltrationOnBuilding`).
Its lattices `𝔤_{x,r}` are the `𝒪`-spans of the centralizer lattice `𝔷_r` and the affine-root
lattices `𝔲_ψ`, `ψ ∈ Ψ_{x,r}` (KP 13.3.3). `IsAdjointCompatible` has two clauses:

* **normalizer**: `Ad(n) 𝔤_{x,r} = 𝔤_{n • x, r}` for every `n ∈ N(F)`, every apartment point
  `x` and every `r ≥ 0`;
* **sharp fixer**: `G(F)^♯_x` lies in the stabilizer of the whole filtration `(𝔤_{x,r})_r`.

These are the two relations of the quotient `G(F) × A / ∼` that defines the reduced building
(KP (7.6.2)). So the lattices on the apartment descend to the building: `g 𝔤_{x,r}` depends
only on the class `[g, x]`. This is the action of KP 13.3.4 on the lattices `𝔤_{x,r}`, restricted
to the apartment.

The theorem uses no hypotheses beyond `hP`. The four model inputs are the Library's proofs
`moyPrasadModel`, `centralizerModel`, `affineRootGroupModel` and `minimalCongruentOrder`. The
order hypothesis `P.MinimalCongruentCentralizerOrder` comes from
`minimalCongruentCentralizerOrder F G P`.

## Auxiliary results

* `ParahoricBuildingData.automorphismMapsPoint_innerIso`: if `g • [x] = [x']` in the reduced
  building, then the inner automorphism `G.innerIso g` maps `x` to `x'` in the sense of
  `AutomorphismMapsPoint`. The witness is `c = g`, with the identity affine map of the apartment
  and translation by `g` on the building. The chart condition is `KPApartmentData.IsChartIso.smul`,
  after `rationalPoints_map_innerIso` rewrites the map that `Int(g)` induces on `G(F)` as
  conjugation by `g`.
* `ParahoricBuildingData.map_adjoint_moyPrasadLie_normalizer`: for `n ∈ N(F)`, the image of the
  model lattice `Lie(𝒢_{x,r})` (`P.moyPrasadLie hG hP h x r`) under `Ad(n)` is
  `Lie(𝒢_{n • x, r})`.
* `ParahoricBuildingData.sharpFixer_le_minimalCongruentMoyPrasad_zero`:
  `G(F)^♯_x ≤ P_{x,0}` for the depth-zero Moy–Prasad group of the minimal congruent centralizer
  filtration.

## Proof of the normalizer transport (`map_adjoint_moyPrasadLie_normalizer`)

1. `apartmentMap_smul` gives `n • [x] = [n • x]`, so by `automorphismMapsPoint_innerIso` the
   automorphism `θ = G.innerIso n` maps `x` to `n • x`.
2. `moyPrasadUnramifiedLiftTransport` upgrades this to the lifted statement
   `AutomorphismMapsLiftedPoint θ x (n • x) L L`, where `L` is the chosen lift
   `P.unramifiedApartmentLift` to the maximal unramified extension.
3. `moyPrasadModel_homs_of_unramified` then gives homomorphisms of integral models
   `φ : 𝒢_{x,r} → 𝒢_{n • x, r}` extending `θ` and `ψ : 𝒢_{n • x, r} → 𝒢_{x,r}` extending
   `θ⁻¹`. That result applies the extension property of KP Corollary 2.10.10 and
   Remark 2.10.19 to the depth-group transports in the chosen lift.
4. `GenericLie.map_innerIso` identifies `Ad(n)` with the Lie algebra map of `θ`. Then
   `φ.map_lieLattice_le` gives `Ad(n) 𝔤_{x,r} ⊆ 𝔤_{n • x, r}`. For the reverse inclusion, take
   `Y ∈ 𝔤_{n • x, r}`. By `ψ.map_lieLattice_le`, `Lie(θ⁻¹) Y ∈ 𝔤_{x,r}`, and its image under
   `Lie(θ)` is `Y` (`GenericLie.map_comp`, `Iso.inv_hom_id`, `GenericLie.map_id`).

## Proof of the sharp-fixer inclusion (`sharpFixer_le_minimalCongruentMoyPrasad_zero`)

`P.minimalCongruentMoyPrasad h x 0` is by definition the depth-zero group of
`P.minimalCongruentCentralizerFiltration h`. `CentralizerFiltration.moyPrasad_zero` identifies
it with the parahoric `P.parahoric {x}` (KP Definition 13.2.1 and Remark 13.2.2: `P_{x,0}` is
the parahoric subgroup), and
`sharpFixer_le_parahoric` gives `G(F)^♯_x ≤ P.parahoric {x}`.

## Proof of the theorem (`lieFiltrationData_isAdjointCompatible`)

* **Normalizer clause.** `moyPrasadLieSpan` (KP 13.3.3) states that the span lattice
  `lieFiltration x r` of the filtration data equals the model lattice `Lie(𝒢_{x,r})`. Rewriting
  both sides with it at `x` and at `n • x` reduces the clause to
  `map_adjoint_moyPrasadLie_normalizer`.
* **Sharp-fixer clause.** Compose `sharpFixer_le_minimalCongruentMoyPrasad_zero` with
  `minimalCongruentMoyPrasad_le_filtrationStabilizer`: the depth-zero Moy–Prasad group `P_{x,0}`
  stabilizes every `𝔤_{x,r}`. This is the action of `𝒢^0_x` on `𝔤_{x,r}` in KP 13.3.4.

## Source

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
  §13.3.1 (p. 470) for `𝔤_{x,r} = Lie(𝒢_{x,r})`;
  §13.3.3 (pp. 470–471) for the span description;
  §13.3.4 (p. 471) for the action of `𝒢^0_x` on `𝔤_{x,r}`;
  (7.6.2) (p. 266) for the quotient description of the reduced building;
  Corollary 2.10.10 (p. 124) for extending homomorphisms to integral models;
  Definition 13.2.1 and Remark 13.2.2 (p. 468) for the Moy–Prasad groups and `P_{x,0}`.
- The authors' corrections (version of 1 November 2024), `kaletha-prasad-2024-corrections`,
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, have no entry
  for §13.3.

The proof above, through the transport of the chosen integral models by inner automorphisms
and the depth-zero Moy–Prasad group, is the route implemented in Lean.
