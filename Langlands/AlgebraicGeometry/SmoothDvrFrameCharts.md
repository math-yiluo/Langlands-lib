# Frame determinants on charts of a smooth scheme over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `π`. Let `Y` be a
smooth scheme over `Spec R`, with generic fibre `j : Y_K ⟶ Y` and structure morphism
`Y_K ⟶ Spec K`. Let `E'` be a global frame of the relative one-forms of `Y_K` over `K`, indexed
by a finite type `κ`. This module attaches to every affine chart of `Y` carrying a basis of
`Ω_{Y/R}` indexed by `κ` the unit of `Γ(Y_K, j⁻¹ N)` that compares this basis with `E'`. It
shows that these units have chart-independent orders along the special fibre, and deduces the
open part `U` of `Y` where the order is minimal. It contains no `sorry` and no new axioms.

## Mathematical content

**Charts.** Every point `w` of `Y` has an affine open neighbourhood `N` on which `Ω_{Y/R}` has a
basis `η` indexed by `κ`. Smoothness gives a standard smooth chart, whose Kähler differentials
are free. The index type of that basis has the cardinality of `κ` because, after transport to
`Y_K`, both bases are bases of the same free module over the nonzero ring `Γ(Y_K, j⁻¹ N)`.
This ring is nonzero because it is `Γ(Y, N)[1/π]`, `π` is a non-zero-divisor (`Y` is flat over
`R`) and `Γ(Y, N)` is nonzero.

**Frame determinant.** The basis `η` transported to `Y_K` is a basis of the relative one-forms
of `Y_K` over `j⁻¹ N`. Its determinant against the frame `E'` is a unit `c(N, η)` of
`Γ(Y_K, j⁻¹ N)`. For the invariant frame of an abelian variety, this is the quotient of a
translation-invariant generator of the top differential forms by a local generator over `R`,
whose orders along the special fibre define the ω-minimal part of a weak Néron model (Bosch,
Lütkebohmert and Raynaud, *Néron Models*, 1990, §4.3, the definition of `ord_ζ` before
Lemma 1 and the proof of Proposition 2 (i)).

**Change of chart.** On an affine chart `N₃` contained in two charts `N₁`, `N₂`, the restrictions
of `c(N₁, η₁)` and `c(N₂, η₂)` differ by the image of the unit `det_{η₁|N₃}(η₂|N₃)` of
`Γ(Y, N₃)`. So the orders of these units at points of the special fibre (`IsOrderAt`, module
`SmoothDvrUnitOrder`) do not depend on the chart. The theorem `exists_minimal_open` of
`SmoothDvrUnitOrder` then produces the open `U` and the minimal order `n₀`.

## Declarations

Namespace `Langlands.AlgebraicGeometry.SmoothDvrFrameCharts`.

- `appLE_id_apply`: the section map of the identity is the restriction map.
- `restrictBasis f hN hN' h η` (for `f : X ⟶ S` with `S` affine) and `restrictBasis_apply`: the
  restriction of a basis of `Γ(Ω_{X/S}, N)` to a smaller affine open `N'`. Its members are the
  restrictions of the members of `η`.
- `genericHom K Y` (abbreviation): the structure morphism `pullback.snd Y.hom
  (specGenericFibreInclusion R K)` of the generic fibre.
- `genericBasis K Y hN η` and `genericBasis_apply`: the transport of a basis `η` of
  `Γ(Ω_{Y/R}, N)` to a basis of the relative one-forms of `Y_K` over `j⁻¹ N`. Its members are
  `formTransport (genericInclusion K Y) (specGenericFibreInclusion R K) pullback.condition le_rfl (η i)`.
- `nontrivial_generic`: for `Y` flat over `R` and a nonempty affine open `N`, the ring
  `Γ(Y_K, j⁻¹ N)` is nontrivial.
- `exists_basis_kaehler`: a standard smooth algebra has a finite basis of Kähler differentials.
- `exists_chart K Y hπ E' w`: every point `w` has an affine open neighbourhood `N` with a basis of
  `Γ(Ω_{Y/R}, N)` indexed by `κ`.
- `frameDet K Y E' hN η`: the unit `(genericBasis K Y hN η).det (globalSectionBasis E' _)` of
  `Γ(Y_K, j⁻¹ N)`; `coe_frameDet` gives its value.
- `map_frameDet`: the restriction of `frameDet` for `η` on `N` to `N' ⊆ N` is `frameDet` of
  `restrictBasis η` on `N'`.
- `frameDet_compat`: for affine `N₃ ⊆ N₁ ∩ N₂` and bases `η₁`, `η₂`, there is a unit `v` of
  `Γ(Y, N₃)` such that the restriction of `frameDet` for `η₁` equals the restriction of `frameDet`
  for `η₂` times `j(v)`.
- `exists_frame_minimal_open K Y E' hπ hne`: for `Y` smooth and quasi-compact over `R` with
  nonempty special fibre, there are charts `N w ∋ w` (affine), bases `η w` of `Γ(Ω_{Y/R}, N w)`
  indexed by `κ`, an open `U` and `n₀ : ℤ`, with three properties. `U` contains every point of
  the generic fibre. `U` contains a point of the special fibre. At every special point `w`,
  every order `n` of `frameDet` for `η w` at `w` satisfies `n₀ ≤ n`, with `w ∈ U` iff `n = n₀`.

## Proofs

`restrictBasis` is `etaleTransportBasis` (module `FormTransportKaehler`) for the identity
morphism, whose ring maps on affine opens are formally étale by
`appLE_formallyEtale_of_isOpenImmersion` (module `FormallyEtaleChartFlat`). Its `_apply`
lemma combines `etaleTransportBasis_apply` with `formTransport_id`. `genericBasis` is
`pullbackTransportBasis` for the pullback square of `Y_K ⟶ Y` over `Spec K ⟶ Spec R`, with the
affine opens `⊤` of `Spec R` and `Spec K`.

`nontrivial_generic`: `Γ(Y_K, j⁻¹ N)` is the localization of `Γ(Y, N)` away from `π`
(`SmoothDvrUnitOrder.isLocalization_app`). The localization map is injective because `π` is a
non-zero-divisor (`resSec_mem_nonZeroDivisors`). `Γ(Y, N)` is nontrivial because it maps to the
local ring at `w`.

`exists_chart`: `Smooth.exists_isStandardSmooth` gives an affine chart `V ∋ w` over an affine
open of `Spec R` with a standard smooth ring map. `exists_basis_kaehler` (via
`Algebra.Presentation.basisKaehler`) gives a basis of the Kähler differentials, moved to
`Γ(Ω_{Y/R}, V)` by `relativeDifferentialsSectionsIso`. It is reindexed by `κ` with
`Basis.indexEquiv`, comparing its generic transport with `globalSectionBasis E'` over the
nontrivial ring `Γ(Y_K, j⁻¹ V)`.

`map_frameDet`: restriction on `Y_K` is transport along the identity (`formTransport_id`). It
sends the generic transport of `η` to the generic transport of `restrictBasis η`, by
`formTransport_comp` and `formTransport_of_restrict`. It sends the frame members on `j⁻¹ N` to
those on `j⁻¹ N'` (`globalSectionBasis_restrict`). `det_comp_semilinear_of_eq` (module
`FormTransportDet`) then identifies the determinants.

`frameDet_compat`: after `map_frameDet`, both determinants are taken on `N₃` against the frame,
with respect to the generic transports of `θ₁ = restrictBasis η₁` and `θ₂ = restrictBasis η₂`.
`Basis.det_mul_det` splits off `det_{jθ₁}(jθ₂)`, and `det_comp_semilinear_of_eq` for the transport
along `j` identifies it with `j(det_{θ₁} θ₂)`. Take `v` to be the unit `det_{θ₁} θ₂`
(`Basis.isUnit_det`).

`exists_frame_minimal_open`: choose a chart and a basis at every point with `exists_chart`. Apply
`SmoothDvrUnitOrder.exists_minimal_open` to the units `frameDet`. Its compatibility hypothesis
holds because an order witness at a special point `x` lies in `N w`, an affine neighbourhood of
`x` inside `N w ∩ N w'` exists, and `frameDet_compat` together with `IsOrderAt.of_eq_mul` moves
the order from one chart to the other.
