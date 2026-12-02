# Proof of `NormalizerApartmentEmbeddingStatement` (KP Proposition 14.4.1(1))

This module proves
`Langlands.Geometry.Building.NormalizerApartmentEmbeddingStatement` at every universe `u`:

```
theorem Langlands.Geometry.Building.normalizerApartmentEmbedding :
    NormalizerApartmentEmbeddingStatement.{u}
```

The setting is that of KP §14.3. `𝔅` is a valid KP building assignment, and
`e : G ⟶ H` is a closed immersion of connected reductive groups over a nonarchimedean local
field `F`. `a_G : A ⟶ G` is the split component of `G`, `m : M ⟶ H` represents `Z_H(A_G)`
with `M` connected reductive, and `e_M ≫ m = e`. With `B_G`, `B_M` the assignment's building
data and `S` the maximal split torus of `B_G`:

1. a point `h · y₀` of an apartment of `M` whose torus contains `S`, with
   `N_G(S)(F)`-stable `V(S)`-orbit, lies in the image of a map `Φ : A(S) → B(M)` with
   `IsNormalizerApartmentEmbedding B_G B_M e_M Φ`;
2. two such maps whose images meet are equal.

## Proof as implemented

The proof assembles the modules under
`Langlands.Geometry.Building.Admissible.ApartmentEmbedding`. After introducing the
hypotheses, it derives the following inputs from the validity of `𝔅`.

- *Group axioms for `M`.* `hDM := (h𝔅 F M hM).groupAxioms : (𝔅.datum F M hM).SatisfiesGroupAxioms`
  (`KPBuildingAssignment.IsAvailableFor.groupAxioms`).
- *A chart metric on `B(M)`.* `ApartmentEmbedding.exists_chartMetric (𝔅.datum F M hM) hDM`
  gives a metric `d` with `IsChartMetric B_M d`: nonpositively curved, `M(F)`-invariant and
  isometric on every translated apartment.
- *`e_M` is a monomorphism.* `e` is a closed immersion, hence a monomorphism, and
  `e = e_M ≫ m` on underlying schemes, so `e_M.hom.hom.left` is a monomorphism
  (`mono_of_mono_fac`). `Over.mono_of_mono_left` gives `Mono e_M.hom.hom`.
- *Centrality.* `ApartmentEmbedding.isCentral_comp_of_isRepresentedBy hm heM` shows that
  `a_G ≫ e_M` is central in `M`.

*Existence.* Let `h`, `φ`, `y₀` with `IsChartTorusMap B_G B_M e_M 1 h φ` and the orbit
hypothesis be given. Two hypotheses of `ApartmentEmbedding.exists_isNormalizerApartmentEmbedding`
remain to be supplied:

- `hL : V(S)^Φ ≤ φ_*⁻¹ V(S')^Φ`, from
  `ApartmentEmbedding.cocharacterMapReal_mem_rootAnnihilator hG hM haG hcen hφ`;
- `hfix`: every algebraically bounded subgroup `K` of `M(F)` fixes a point of `B(M)`. This is
  the first part of the published Bruhat–Tits fixed point theorem
  `Langlands.Geometry.Building.boundedSubgroupFixedPoint` (the conclusion of KP
  Corollary 4.2.14 for the axioms of §4.2). It is applied to the parahoric data `(𝔅.datum F M hM).base`, its realization and
  splitting, and the clauses `building`, `boundedSubgroups`, `affineStructure`,
  `affineRootSystem.rootReflections`, `affineRootSystem.apartmentAxioms`,
  `affineRootSystem.compatibleApartmentFacets` and `titsSystem` of `hDM`.

The existence theorem then gives `Φ`.

*Uniqueness.* `ApartmentEmbedding.eq_of_isNormalizerApartmentEmbedding` applies with the chart
metric `d` and the reflection representatives `(𝔅.datum F G hG).rootDatum` of the relative
roots of `(G, S)`.

The supporting modules, in dependency order:

| Module | Content |
| --- | --- |
| `ApartmentEmbedding.ChartMetric` | `IsChartMetric`, `exists_chartMetric` |
| `ApartmentEmbedding.ChartTranslation` | Action of lattice points `c(ϖ)` and of `N_G(S)(F)` on charts |
| `ApartmentEmbedding.ChartAgreement` | Two charts through `S` agreeing at one point agree everywhere; `N_G(S)(F)` acts on a chart affinely with the Weyl action as derivative |
| `ApartmentEmbedding.RootAnnihilator` | `φ_*` maps `V(S)^Φ` into `V(S')^Φ` and is injective modulo them; no nonzero `N_G(S)(F)`-fixed vectors in `V(S)/V(S)^Φ` |
| `ApartmentEmbedding.Uniqueness` | Part 2 |
| `ApartmentEmbedding.Existence` | Part 1 |

## Relation to the source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Proposition 14.4.1 and its
proof (printed pp.498–499, PDF pp.529–530). Also used are Proposition 9.7.2(1) (printed p.369),
the metric of §4.2, and Corollary 4.2.14 (printed p.173), the Bruhat–Tits fixed point theorem
used in the proof.

The existence part follows KP's argument, with one change. Instead of invoking Axiom 4.1.4 to
obtain the isomorphism `A(S, G) → Y`, the proof constructs it. Fix a base point `z₀ ∈ A(S)`.
An element `n ∈ N_G(S)(F)` acts on the chart of `B(M)_S` through the given point as an
affine map with linear part the Weyl action and with displacement `D(n) ∈ V(S)/V(S)^Φ`. On
`A(S)` it acts with displacement `n · z₀ − z₀`. `D` itself does not vanish on `Z_G(S)(F)`:
a lattice point `c(ϖ)` of `S(F)` has `D(c(ϖ)) = [(-1) ⊗ c]`. The proof first shows that the
target displacement `D(n)` and the source displacement `n · z₀ − z₀` agree for
`n ∈ Z_G(S)(F)`. KP's steps for this are the fixed point of `Z_G(S)(k)¹`, the finite index of
the image of `S(k)` and the translation by `−ω_S`. So the cocycle
`c(n) = D(n) − (n · z₀ − z₀)` vanishes on `Z_G(S)(F)` and descends to the finite relative Weyl
group. Averaging `c` over that group gives the base point of the embedding. The uniqueness part is the
uniqueness of an `N_G(S)(k)`-equivariant isomorphism of affine spaces over `V(S/A_G)`, which
KP uses in part (2) of the proof. Here it is proved from the absence of nonzero fixed vectors
of `N_G(S)(F)` in `V(S)/V(S)^Φ`. In both parts, the chart metric on `B(M)` takes the place of
KP's appeal to the action of `V(S/A_G)` on `B(M)_S`: it shows that charts of `B(M)_S` through
`S` that agree at one point agree everywhere.
