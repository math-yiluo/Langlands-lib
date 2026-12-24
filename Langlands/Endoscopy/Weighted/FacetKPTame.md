# The lattice identification through a tamely ramified splitting field

This module states two results about base change to a finite tamely ramified
Galois extension and proves that, together with three statements of the Library,
they imply `FacetKPLatticeStatement` of `Langlands.Endoscopy.Weighted.FacetKP`.
It states the two results and does not prove them; its theorem
`facetKPLattice_of_tameSplit` is the reduction.

## Setting and notation

`𝔅` is a valid KP building assignment (`KPBuildingAssignment.IsValid`) whose
data satisfy unramified descent. For a nonarchimedean local field `F` and a
connected reductive `F`-group `G`, `kpLieFiltration (𝔅.datum F G hG) hP` is the
family of Moy–Prasad Lie lattices `𝔤_{x,r} = Lie(𝒢_{x,r})` of KP §13.3.1 on the
apartment of the datum, `lieFiltrationReal x r` its extension to real depths,
and, given `hL : IsAdjointCompatible`, `lieFiltrationOnBuilding hL y r` the
lattice `𝔤_{y,r}` at a point `y` of the reduced building `B(G)`; at
`y = g · x` it is `Ad(g) 𝔤_{x,r}` (`lieFiltrationOnBuilding_smul_apartmentMap`).
The lattices are `𝒪_F`-submodules of `GenericLie 𝒪[F] G`, the Lie algebra
`𝔤(F)` of `G`.

For a finite extension `l/F`, `G_l = baseChanged F l G` and `B(G_l)` is the
reduced building `𝔅` assigns to `G_l` over `l` (`baseChangeBuilding`). The map
`GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G : 𝔤(F) → 𝔤(l)` is the base change of Lie
algebras (`Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension`).
The hypotheses on `l` are those of `TameBuildingDescentStatement`
(`Langlands.Geometry.Building.TameDescent.BuildingDescent`): `l/F` is finite and
Galois, its valuation extends that of `F` (`IsValuationExtension F l`), and its
ramification index `e`, defined by `ord_l = e · ord_F` on `F^×`
(`IsRamificationIndex F l e`), is not divisible by the residue characteristic.
The normalized valuation of `l` takes the value `1` on a uniformizer of `l`, so
the depth `r` over `F` corresponds to the depth `e r` over `l`.

## Statements

### `KPLieTameDescentStatement`

Let `ρ` be an action of `Gal(l/F)` on `B(G_l)` in the sense of
`IsGaloisBuildingAction`, and `ι : B(G) → B(G_l)` a map satisfying
`IsTameDescentEmbedding` for `ρ` and `e` (injective, `G(F)`-equivariant, onto the
`ρ`-fixed points, with the apartment and metric clauses of KP Theorem 12.9.2).
Let `hP`, `hPl` be the apartment axioms of the data of `G` and `G_l`, and `hL`,
`hLl` the compatibility of their lattice families with the building quotient.
Then for every `y ∈ B(G)`, every real `r` and every `X ∈ 𝔤(F)`:

`X ∈ 𝔤(F)_{y,r}` if and only if the image of `X` in `𝔤(l)` lies in
`𝔤(l)_{ι(y), e r}`.

In other words, `𝔤(F)_{y,r} = 𝔤(F) ∩ 𝔤(l)_{ι(y), e r}`. No chart enters this
statement.

### `FacetTameSplitLatticeStatement`

The hypotheses are those of `FacetKPLatticeStatement`: a valid assignment with
unramified descent, `WaldspurgerGood N (ringChar k)`, the rank bound
`Module.finrank ℤ D.X ≤ N`, a chart `C` with `C.NormalizedBy w` and
`C.Realizes t`, and a position `v` of `t` (`t.Position v`). The conclusion is
that there exist

* a field `l` with a structure of nonarchimedean local field, finite and Galois
  over `F`, whose valuation extends that of `F`;
* a natural number `e` with `IsRamificationIndex F l e`, not divisible by the
  residue characteristic of `F`;
* an `F`-algebra embedding `j : l → F^sep` into the separable closure, such that
  every `σ ∈ Gal(F^sep/F)` fixing `j(l)` pointwise fixes every root vector
  `C.root a` of the chart;

such that for every action `ρ` of `Gal(l/F)` on `B(G_l)` with
`IsGaloisBuildingAction` and every proof `hPl` of the apartment axioms of the
datum of `G_l`, there are a point `x'` of the apartment of that datum and
`h ∈ G(l)` with

* `ρ(σ)(h · x') = h · x'` for every `σ ∈ Gal(l/F)`, and
* for every rational `d` and every `X ∈ 𝔤(F)`: the image of `X` in the
  geometric Lie algebra lies in the split-bound set `C.splitBound v d` exactly
  when `Ad(h⁻¹)` of the image of `X` in `𝔤(l)` lies in
  `𝔤(l)_{x', e d}` (`lieFiltrationReal x' (e * d)`).

Only the vectors `X ∈ 𝔤(F)` enter the second clause; the clause on `j` records
that `l` contains the field of definition of the chart's root vectors, and the
reduction below does not use it.

## Mathematical origin

**Tamely ramified descent of the lattices.** KP Proposition 12.9.4 is stated
over the maximal unramified extension `K` of `F`: for a finite tamely ramified
Galois extension `L/K` with group `Θ` and a point `x` of `B(G_K)`, the
Moy–Prasad group `G(K)_{x,f}` is the group of `Θ`-fixed points of
`G(L)_{x,F}`, and the smooth model `𝒢_{x,f}` is the `Θ`-fixed point scheme of
the corresponding model of the Weil restriction `R_{L/K}(G_L)`, for concave `f`
with `f(0) > 0`. Taking Lie algebras of the models for the constant function
`f = r > 0` (KP §13.3.1, where `𝔤_{x,r}` is the Lie algebra of `𝒢_{x,r}`) gives
the fixed-point description of the Lie lattices over `K`. Applied to
`L = lK`, the compositum of `l` and `K` in `F^sep`, and combined with the
unramified descent `𝔤_{x,r} = (𝔤(K)_{x,r})^{Gal(K/F)}` of KP §13.3.3 over `F`
and its analogue over `l`, this gives
`𝔤_{x,r} = 𝔤(F) ∩ 𝔤(l)_{ι(x), e r}` for `r > 0`, the factor `e` coming from the
normalization `ord_l = e · ord_F` used by the apartment clause of KP Theorem
12.9.2. The periodicity `𝔤_{x,r+n} = 𝔪^n 𝔤_{x,r}` (KP Proposition 8.5.16, used in
§13.3.1 to define `𝔤_{x,r}` for all real `r`) extends this to every real `r`,
since a uniformizer of `F` is `ϖ_l^e` times a unit of `𝒪_l`.

**The split identification.** Under the prime condition every maximal torus
of `G` splits over a tamely ramified extension (the Markdown page of
`FacetKP` explains this use of `WaldspurgerGood N p`), so a finite tamely
ramified Galois extension `l` contained in the separable closure carries the
chart: the root vectors `C.root a` are defined over `l` and the chart's torus
`T` is split over `l`. Over `l`, the point `v` of the apartment of `T` is a
point `h · x'` of `B(G_l)`, `h` conjugating the maximal split torus of the
datum of `G_l` onto `T`. KP §13.3.3 describes the lattices at such a point by
a Chevalley–Steinberg basis: `𝔤(l)_{h·x', s}` is the sum of the depth-`s`
lattice of `Lie(T)` and of the root lines `ϖ_l^{⌈s - a(h·x')⌉} 𝒪_l X_a`. With
`ord_l = e · ord_F` and the normalization `C.NormalizedBy w` of the root vectors
(see the Markdown page of `FacetKP`), these are the split-bound sets at depth
`d = s / e`, intersected with `𝔤(l)`. By `C.Realizes t` and `t.Position v`
the split-bound sets are stable under the Galois group
(`Chart.Realizes.position_iff`), and since the Galois action on `B(G_l)`
(KP Axiom 4.1.17, §9.2.1) transports the Moy–Prasad lattices and the lattices
determine the point, `h · x'` is fixed by `Gal(l/F)`.

## The reduction

`facetKPLattice_of_tameSplit` takes `FacetTameSplitLatticeStatement`,
`KPLieTameDescentStatement`, `KPAdjointCompatibleStatement` (module `FacetKP`),
`GaloisBuildingActionStatement` and `TameBuildingDescentStatement` and proves
`FacetKPLatticeStatement`. Given the hypotheses of the target:

1. `FacetTameSplitLatticeStatement` gives `l`, `e` and, for the action `ρ` of
   `GaloisBuildingActionStatement` and the apartment axioms of the datum of
   `G_l` (the field `affineRootSystem.apartmentAxioms` of the validity of `𝔅`
   at `G_l`), a `ρ`-fixed point `h · x'` with the lattice identification.
2. `TameBuildingDescentStatement` gives a descent embedding `ι` for `ρ`; since
   its image is the set of `ρ`-fixed points, `h · x' = ι(y)` for some
   `y ∈ B(G)`, and `y = g · x` with `x` in the apartment
   (`ValuationBuildingData.exists_smul_apartmentMap`).
3. `KPAdjointCompatibleStatement` gives `hL` and `hLl` for the data of `G` and
   `G_l`. For `X ∈ 𝔤(F)` the chain of equivalences is
   `splitBound ↔ Ad(h⁻¹) X_l ∈ 𝔤(l)_{x', e d} ↔ X_l ∈ 𝔤(l)_{h·x', e d}
   = 𝔤(l)_{ι(g·x), e d} ↔ X ∈ 𝔤(F)_{g·x, d} = Ad(g) 𝔤_{x,d}
   ↔ Ad(g⁻¹) X ∈ 𝔤_{x,d}`, using `lieFiltrationOnBuilding_smul_apartmentMap`
   twice and `KPLieTameDescentStatement` for the middle step. This is
   `Chart.KPLatticeAt` at `x` and `g`.

The private lemma `mem_map_adjoint_iff` (membership in `Ad(g) M` is membership
of `Ad(g⁻¹) X` in `M`) is the only auxiliary result.

## Sources

- T. Kaletha and G. Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge
  University Press, 2023 (source `kaletha-prasad-2023-bruhat-tits-new-approach`):
  Proposition 8.5.16, printed p. 319 (PDF p. 350), periodicity of the models
  `𝒢_{x,f}`; Theorem 12.9.2 and Proposition 12.9.4, printed pp. 464–465 (PDF
  pp. 495–496), tamely ramified descent of the building and of the Moy–Prasad
  groups and models; §13.3.1 and §13.3.3, printed pp. 470–471 (PDF pp. 501–502),
  the lattices `𝔤_{x,r}` and their description by a Chevalley–Steinberg basis;
  Axiom 4.1.17 and §9.2.1 for the Galois action on the building of a base
  change. The authors' corrections of 1 November 2024
  (`kaletha-prasad-2024-corrections`) contain no entry for §13.3,
  Proposition 8.5.16, Theorem 12.9.2 or Proposition 12.9.4; their entry for
  Chapter 12 moves a sentence in the statement of Proposition 12.8.5, which the
  proof of Proposition 12.9.4 applies.

## Provenance

Derived. `KPLieTameDescentStatement` is the Lie-algebra form of KP Proposition
12.9.4, extended to all real depths by KP Proposition 8.5.16 and written for
the descent embedding of `TameBuildingDescentStatement`.
`FacetTameSplitLatticeStatement` is the identification of the chart lattices
with Moy–Prasad lattices over a tamely ramified splitting field (KP §13.3.3),
together with the Galois-fixedness of the resulting point; it is the part of
`FacetKPLatticeStatement` that remains after the descent from `l` to `F`.
