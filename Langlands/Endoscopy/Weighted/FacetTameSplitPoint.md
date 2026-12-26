# The tame splitting field of a chart and the split point over it

This module splits `FacetTameSplitLatticeStatement` of
`Langlands.Endoscopy.Weighted.FacetKPTame` into two statements and proves that
together they imply it. It defines the predicate `Chart.RationalOver`, states
`FacetTameSplitFieldStatement` and `FacetTameSplitPointStatement`, and does not
prove these two statements; its theorem `facetTameSplitLattice_of_fieldPoint` is
the reduction.

## Setting and notation

`F` is a nonarchimedean local field with residue field `k`, `F^sep` its
separable closure (`SeparableClosure F`), and `C : Chart R P` a chart of a
connected reductive `F`-group `C.G` (module `Langlands.Endoscopy.Weighted.FacetChart`):
`C.expand` identifies `ToralPoint D F^sep × (R → F^sep)` with the geometric Lie
algebra of `C.G`, the first factor parametrizing the Lie algebra of the chart's
torus and the second the span of the root vectors `C.root a`. Elements
`σ ∈ Gal(F^sep/F)` act on the geometric Lie algebra, and `galoisValues σ`
(module `Langlands.Endoscopy.Weighted.RegularParameter`) applies `σ` to the
values of a toral point.

The notation for the building assignment `𝔅`, the base change `G_l`, the building
`B(G_l)`, the lattices `kpLieFiltration … lieFiltrationReal x r`, the base change
of Lie algebras `GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l` and the hypotheses on `l`
(`IsValuationExtension F l`, `IsRamificationIndex F l e`, `e` not divisible by the
residue characteristic `ringChar 𝓀[F]`) is that of the Markdown page of
`FacetKPTame`. In particular `ord_l = e · ord_F` on `F^×`, so the depth `d` over
`F` corresponds to the depth `e d` over `l`.

## `Chart.RationalOver`

For a field `l` with an `F`-algebra embedding `j : l → F^sep`,
`C.RationalOver j` says that the chart is defined over `j(l)`: for every
`σ ∈ Gal(F^sep/F)` fixing `j(l)` pointwise,

* `tangent`: `σ · C.expand (X, 0) = C.expand (σ ∘ X, 0)` for every
  `X ∈ ToralPoint D F^sep`, where `σ ∘ X` is `galoisValues σ` applied to `X`;
* `root`: `σ · C.root a = C.root a` for every root `a ∈ R`.

The first clause says that the toral coordinates of the chart are
`Gal(F^sep/j(l))`-equivariant, that is, defined over `j(l)`; the second says
that the root vectors are `j(l)`-rational.
It is the analogue over `j(l)` of the predicate `SplitChart.Rational` of
`Langlands.Endoscopy.Weighted.FacetSplitChart`, which asks the same of a split
chart for the whole Galois group of its base field.

## Statements

### `FacetTameSplitFieldStatement`

For every chart `C` and transport `t` with `C.Realizes t` there are

* a field `l` with a structure of nonarchimedean local field, finite and Galois
  over `F`, whose valuation extends that of `F`;
* a natural number `e` with `IsRamificationIndex F l e`, not divisible by the
  residue characteristic of `F`;
* an `F`-algebra embedding `j : l → F^sep`

such that `C.RationalOver j`. No hypothesis on the residue characteristic, on a
building or on a normalization of the chart enters this statement.

### `FacetTameSplitPointStatement`

The hypotheses are those of `FacetTameSplitLatticeStatement` (a valid
assignment `𝔅` with unramified descent, `WaldspurgerGood N (ringChar k)`, the
rank bound `Module.finrank ℤ D.X ≤ N`, `C.NormalizedBy w`, `C.Realizes t` and
`t.Position v`), together with a field `l` with a structure of nonarchimedean
local field, finite and Galois over `F`, whose valuation extends that of `F`, a
natural number `e` with `IsRamificationIndex F l e` not divisible by the
residue characteristic, and an `F`-algebra embedding `j : l → F^sep` with
`C.RationalOver j`. The conclusion is that for every action `ρ` of `Gal(l/F)`
on `B(G_l)` with `IsGaloisBuildingAction` and every proof `hPl` of the apartment
axioms of the datum of `G_l`, there are a point `x'` of the apartment of that
datum and `h ∈ G(l)` with

* `ρ(σ)(h · x') = h · x'` for every `σ ∈ Gal(l/F)`, and
* for every rational `d` and every `X ∈ 𝔤(F)`: the image of `X` in the
  geometric Lie algebra lies in `C.splitBound v d` exactly when `Ad(h⁻¹)` of the
  image of `X` in `𝔤(l)` lies in `𝔤(l)_{x', e d}` (`lieFiltrationReal x' (e * d)`).

The conclusion is the conclusion of `FacetTameSplitLatticeStatement` for the
given `l`, `e` and `j`; the statement asks it for every such field over which
the chart is defined, not only for one.

## Mathematical origin

**The splitting field.** The clause `tame` of `C.Realizes t` says that every
`σ ∈ Gal(F^sep/F)` fixing the framed tame field `B.tameField`
(`TameFrame.tameField`, module `Langlands.Endoscopy.Weighted.FieldComparison`)
fixes every root vector, and the clause `tangent`, applied to the elements of
`Gal(F^sep/F)` that fix `B.tameField`, gives the equivariance of the toral
coordinates for these elements. So the chart is defined over `B.tameField`, a
tamely ramified Galois extension of `F` inside `F^sep`. The root vectors and the
images under `C.expand` of a basis of the toral coordinates are finitely many
vectors with coordinates in `F^sep`, so they are fixed by an open subgroup of
`Gal(F^sep/F)`; by the Galois correspondence for the profinite group
`Gal(F^sep/F)` the chart is then defined over a finite extension of `F` inside
`B.tameField`, and its Galois closure `l` inside `B.tameField` is finite, Galois
and tamely ramified over `F`. A finite extension of a nonarchimedean local field
is again one, its valuation extending that of `F`, and the ramification index of
a tamely ramified extension is prime to the residue characteristic.

**The split point.** This is the second paragraph of the Markdown page of
`FacetKPTame`, written for a given splitting field. The root vectors are
`l`-rational (clause `root` of `Chart.RationalOver`). An element `σ` of
`Gal(F^sep/F)` fixing `j(l)` acts on the toral coordinates through its values
(clause `tangent`) and, by the clauses `tangent` and `torus` of `C.Realizes t`,
through the weight action `t.weight τ` of the tame operator `τ` it realizes;
so `t.weight τ`, an automorphism of finite order of `D.X`, acts trivially on
`D.X ⊗ F^sep`, hence is trivial when `F` has characteristic `0`, when `D.X = 0`,
or when the residue characteristic `p` is odd (an automorphism of finite order of
a lattice that is trivial modulo an odd prime is trivial); the prime condition
`WaldspurgerGood N p` gives `N + 2 ≤ p`, so `p` is odd once
`Module.finrank ℤ D.X ≤ N` and `D.X ≠ 0`.
The clause `torus` then shows that the chart's torus `T` is split over `l`, so
`T_l` is a maximal split torus of `G_l` and the
point `v` of the apartment of `T` is a point `h · x'` of `B(G_l)`, `h`
conjugating the maximal split torus of the datum of `G_l` onto `T_l`. By KP
§13.3.3 the lattice `𝔤(l)_{h·x', s}` is the sum of the depth-`s` lattice of
`Lie(T_l)` and of the root lines `ϖ_l^{⌈s - a(h·x')⌉} 𝒪_l X_a` for a
Chevalley–Steinberg basis `X_a`. With `ord_l = e · ord_F` and the normalization
`C.NormalizedBy w` of the root vectors, these lattices, intersected with `𝔤(F)`,
are the split-bound sets at depth `d = s / e`. The split-bound sets are stable
under the Galois group (`Chart.Realizes.position_iff`), and the Galois action on
`B(G_l)` (KP Axiom 4.1.17, §9.2.1) transports the Moy–Prasad lattices, which
determine the point; so `h · x'` is fixed by `Gal(l/F)`.

## The reduction

`facetTameSplitLattice_of_fieldPoint` takes `FacetTameSplitFieldStatement` and
`FacetTameSplitPointStatement` and proves `FacetTameSplitLatticeStatement`.
Given the hypotheses of the target, `FacetTameSplitFieldStatement` applied to
`C.Realizes t` gives `l`, `e`, `j` and `C.RationalOver j`. The clause on root
vectors required by the target is the clause `root` of `C.RationalOver j`, and
the remaining conclusion is `FacetTameSplitPointStatement` applied to the
hypotheses of the target and to `l`, `e`, `j`.

## Sources

- T. Kaletha and G. Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge
  University Press, 2023 (source `kaletha-prasad-2023-bruhat-tits-new-approach`):
  §13.3.1 and §13.3.3, printed pp. 470–471 (PDF pp. 501–502), the lattices
  `𝔤_{x,r}` and their description by a Chevalley–Steinberg basis; Axiom 4.1.17
  and §9.2.1 for the Galois action on the building of a base change. The
  authors' corrections of 1 November 2024 (`kaletha-prasad-2024-corrections`)
  contain no entry for §13.3.

## Provenance

Derived. `Chart.RationalOver` is `SplitChart.Rational` written for a chart and
the subgroup of `Gal(F^sep/F)` fixing a subfield of `F^sep`. `FacetTameSplitFieldStatement` is the existence of a finite
tamely ramified Galois splitting field of a chart, obtained from the clauses
`tame` and `tangent` of `Chart.Realizes` and the finiteness of the data of a
chart. `FacetTameSplitPointStatement` is the identification of the chart
lattices with Moy–Prasad lattices over such a field (KP §13.3.3) together with
the Galois-fixedness of the resulting point; it is the part of
`FacetTameSplitLatticeStatement` that remains once a splitting field is chosen.
