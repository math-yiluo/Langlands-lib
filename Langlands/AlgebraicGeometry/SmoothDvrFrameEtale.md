# Flatness of morphisms into the ω-minimal part of a smooth scheme over a DVR

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `π`. Let `W` be a
smooth scheme over `Spec R`, with charts `N w`, bases `η w` of `Ω_{W/R}` and frame determinants
`c w` attached to a global frame `E'` of the relative one-forms of the generic fibre `W_K`
(module `SmoothDvrFrameCharts`). Let `U` and `n₀` be the open part of minimal order and the
minimal order. This module proves the following. Take a scheme `X` with a morphism `pZ` to a
scheme `Z` over `Spec R`, and morphisms `x, v : X ⟶ W` over `R`. Assume:

- `pZ` is smooth, and the composite `X ⟶ Z ⟶ Spec R` is flat;
- `(pZ, x)` is an open immersion into `Z ×_R W`, and `x` maps `X` into `U`;
- `v` and `x` transport the members of `E'` to the same forms on the generic fibre `X_K`.

Then `v` maps `X` into `U` and `(pZ, v) : X ⟶ Z ×_R W` is flat. When `Z` is smooth over `R` and
`X` is open in `Z ×_R U`, as in the proof of `OmegaMinimalOpenStatement`, the first assumption
holds. The flatness of `X` over `R` cannot be dropped. Take `Z = Spec k` for the residue field
`k`, `W = Spec R[t]` with the frame `dt`, `X = Spec k[t]` with `x` the inclusion, and let `v` be
the zero section over `Spec k`. Then `X_K` is empty, so the third assumption holds, but
`(pZ, v)` is not flat. The argument adapts the order comparison of Bosch, Lütkebohmert and
Raynaud, *Néron Models*, 1990, §4.3, Lemma 1 (printed pp. 104–105), to affine charts of the
given morphisms. The module contains no `sorry` and no new axioms.

## Mathematical content

Fix `y ∈ X`, an affine open `A ∋ pZ(y)` of `Z`, and the charts `N(v y)`, `N(x y)` of `W`.
On the affine charts `A ×_R N w` of `Z ×_R W`, the bases `η w` give bases of `Ω_{Z ×_R W / Z}`.
On an affine open `G ∋ y` of `X` lying over the chart of `x y`, transport along the open
immersion `(pZ, x)` gives a basis `ψ` of `Ω_{X/Z}`. Let `b ∈ Γ(X, G)` be the determinant, with
respect to `ψ`, of the transports along `(pZ, v)` of the chart basis of `A ×_R N(v y)`.

1. **Frame identity on `X_K`.** Restrict to the generic fibre `X_K` and use that `vK` and `xK`
   transport the frame `E'` in the same way. The frame identity of module `FormTransportDet`
   gives `vK^*(c(v y)) · j(b) = xK^*(c(x y))` in `Γ(X_K, j⁻¹ G)`.
2. **Special points.** If `y` lies on the special fibre, the units `c` have orders `n₁` at `v y`
   and `n₂ = n₀` at `x y ∈ U`, with `n₀ ≤ n₁`. Pulling the order equations back to `X_K` gives
   `π^{n₁} · j(u₁) · j(b) = π^{n₂} · j(u₂)` with units `u₁, u₂` of `Γ(X, G)`. The element `π` is
   a non-zero-divisor of `Γ(X, G)` because `X` is flat over `R`. It is not a unit because `G`
   contains a point of the special fibre. Comparison in `Γ(X, G)[1/π]` then gives `n₁ = n₂` and
   `b` a unit, so `v y ∈ U`.
3. **Generic points.** If `y` lies on the generic fibre, choose `G` inside the locus where `π` is
   invertible. Then `Γ(X, G) → Γ(X_K, j⁻¹ G)` is an isomorphism and `b` is a unit by the
   identity of step 1. Also `v y ∈ U`, since `U` contains the generic fibre.
4. **Étaleness and flatness.** If `b` is a unit, the transported family is a basis of `Ω_{X/Z}`
   on `G` (`Basis.is_basis_iff_det`). The Jacobian criterion of module `FormTransportKaehler`
   shows that the ring map of `(pZ, v)` from the chart to `G` is formally étale. Since these
   charts cover `X`, the morphism `(pZ, v)` is étale and hence flat (module
   `FormallyEtaleChartFlat`).

## Declarations

Namespace `Langlands.AlgebraicGeometry.SmoothDvrFrameCharts`.

General lemmas:
- `formTransport_formTransport`: transport along two successive squares is transport along the
  composite square.
- `le_preimage_comp`: inclusions of opens along a factorization `f ≫ g = h`.
- `eq_and_isUnit_of_zpow_mul_eq`: if `π^n · u · b = π^m · u'` in `L = A[1/π]` with units `u, u'`
  of `A`, `m ≤ n`, and `π` a non-zero-divisor and not a unit of `A`, then `n = m` and `b` is a
  unit.
- `isUnit_of_isUnit_algebraMap`: if `π` is a unit of `A`, an element of `A` whose image in
  `A[1/π]` is a unit is a unit.
- `exists_affine_le`, `isUnit_res_of_le_basicOpen`, `isUnit_resSec_of_le_basicOpen`: affine
  neighbourhoods inside opens, and restrictions of a global section to opens inside its basic
  open are units.

Charts and generic fibres:
- `prodChart W N z A w` (abbreviation): the open `A ×_R N w` of `Z ×_R W`;
  `isAffineOpen_prodChart`; `prodBasis` and `prodBasis_apply`: the transported basis of the
  relative one-forms of `Z ×_R W ⟶ Z`.
- `graphMap W z pZ x hx` (abbreviation): `(pZ, x) : X ⟶ Z ×_R W`; `graphMap_fst`,
  `graphMap_snd`, `le_graphMap_fst`, `le_graphMap_snd`, `mem_graphMap_prodChart`.
- `sourceBasis` and `sourceBasis_apply`: for `(pZ, x)` an open immersion and an affine open `G`
  over a chart, the basis of `Γ(Ω_{X/Z}, G)` transported from the chart. Its members are
  `formTransport x z hx _ (η w i)`.
- `srcOver z pZ`, `srcFibre`, `srcIncl`, `srcHom` (abbreviations): `X` as a scheme over `Spec R`
  through `pZ ≫ z`, its generic fibre `X_K`, the inclusion `X_K ⟶ X` and the structure morphism
  `X_K ⟶ Spec K`. `baseFibreMap` is `X_K ⟶ Z_K`. `xFibre` is the map `X_K ⟶ W_K` induced by `x`,
  and `xFibre_fst` its compatibility. `isPullback_srcIncl` says that `X_K` is the pullback of
  `Z_K ⟶ Z` along `pZ`. `srcIncl_le_xFibre` and `srcIncl_le_of_eq` are inclusions of opens.

The argument:
- `frameDet_mul_det_eq`: the frame identity of step 1. Hypotheses: `vK : X_K ⟶ W_K` restricts `v`
  (`hvK`), lies over `Spec K` (`hvK'`), and transports the members of `E'` like `xFibre` (`hinv`).
- `appLE_resSec`, `appLE_genericInclusion_app`, `appLE_eq_of_order`: pulling back restrictions of
  `π`, images of sections of `W`, and order equations along a morphism over `R` and its generic
  fibre.
- `chartDet` (definition): the determinant `b`.
- `chartDet_special`: step 2, `n₁ = n₂` and `IsUnit b`. Hypotheses: `X` flat over `R`
  (`[Flat (srcOver z pZ).hom]`), `G` containing a point of the special fibre, order equations
  for the frame determinants of `w₁` and `w₂` on neighbourhoods of `v(G)` and `x(G)`, and
  `n₂ ≤ n₁`.
- `chartDet_generic`: step 3, `IsUnit b` when the restriction of `π` to `G` is a unit.
- `formallyEtale_of_isUnit_chartDet`: step 4, the ring map of `(pZ, v)` on the chart is formally
  étale if `b` is a unit.
- `mem_and_exists_formallyEtale`: assume `(pZ, x)` is an open immersion, `pZ` is smooth
  (`[Smooth pZ]`), `X` is flat over `R` (`[Flat (srcOver z pZ).hom]`) and `W` is smooth over `R`.
  Assume also that `U` and `n₀` have the defining properties produced by
  `exists_frame_minimal_open`, that `x` maps `X` into `U`, and that `vK` satisfies the frame
  hypothesis. Then for every `y`, `v y ∈ U`, and there are affine opens `UT ⊆ Z`,
  `D ⊆ Z ×_R W` and `G ∋ y` on which `(pZ, v)` is formally étale.
- `mem_and_flat`: under the same hypotheses, `v` maps `X` into `U`, and `graphMap W z pZ v hv`
  is flat.

## Proofs

`frameDet_mul_det_eq`: the basis `ψ` of `Ω_{X/Z}` on `G` is transported to `X_K` along the
pullback square `isPullback_srcIncl` (`pullbackTransportBasis`). Transports compose
(`formTransport_formTransport`), and `vK ≫ j_W = j_X ≫ v`, `xFibre ≫ j_W = j_X ≫ x` (the latter
because `(pZ, x)` followed by the second projection is `x`). So the transported `ψ` is the
transport along `xFibre` of the generic chart basis of `x y`. The transport of the family
defining `b` is the transport along `vK` of the generic chart basis of `v y`.
`appLE_det_mul_det_formTransport` (module `FormTransportDet`) gives the identity, and
`det_comp_semilinear_of_eq` turns the transported determinant into `j(b)`.

`appLE_eq_of_order`: restrict the order equation `c = π^n · j(u)` to the witness chart
(`Scheme.Hom.map_appLE`), use multiplicativity, and identify the pullback of `j(u)` along `vK`
with `j(v^* u)` (`appLE_genericInclusion_app`, from `Scheme.Hom.comp_appLE` and
`Scheme.Hom.appLE_comp_appLE`). For the pullback of the unit `π`, use `appLE_resSec`.

`eq_and_isUnit_of_zpow_mul_eq`: write `n = m + d`, cancel the unit `π^m` of `L`, and use
injectivity of `A → L` (`IsLocalization.injective`, as `π` is a non-zero-divisor). This gives
`π^d · u · b = u'` in `A`. Hence `b` is a unit, and `d = 0` because otherwise `π` would be a unit.
`isUnit_of_isUnit_algebraMap`: if `π` is a unit, `A → L` is an isomorphism
(`IsLocalization.atUnits`).

`chartDet_special` combines `frameDet_mul_det_eq`, `appLE_eq_of_order` for `v` and for `x`, and
`eq_and_isUnit_of_zpow_mul_eq` for `A = Γ(X, G)`. Here `A[1/π] = Γ(X_K, j⁻¹ G)` by
`SmoothDvrUnitOrder.isLocalization_app`, `π` is a non-zero-divisor by flatness of `X` over `R`
(`resSec_mem_nonZeroDivisors`), and `π` is not a unit since `G` contains a special point
(`not_isUnit_resSec`). `chartDet_generic` uses that the frame determinants are units, so `j(b)`
is a unit by the frame identity, and then applies `isUnit_of_isUnit_algebraMap`.

`formallyEtale_of_isUnit_chartDet`: by `Basis.is_basis_iff_det`, the transported family is
linearly independent and spanning. `Basis.mk` turns it into a basis, and
`formallyEtale_of_formTransport_basis` (module `FormTransportKaehler`) applies, with formal
smoothness of `pZ` on the charts from `appLE_formallySmooth_of_smooth` (module
`FormallyEtaleChartFlat`).

`mem_and_exists_formallyEtale`: choose `A` and an affine `G ∋ y` inside the preimages of both
charts, and, at special points, inside the order witnesses of `v y` and `x y` (given by
`SmoothDvrUnitOrder.exists_isOrderAt`; `n₂ = n₀` and `n₀ ≤ n₁` by the defining property of `U`).
At generic points, choose `G` inside the basic open of `π` (`mem_basicOpen_pullSec_iff`). Apply
`chartDet_special` or `chartDet_generic`, then `formallyEtale_of_isUnit_chartDet`.

`mem_and_flat` combines `mem_and_exists_formallyEtale` with `flat_of_formallyEtale_appLE`
(module `FormallyEtaleChartFlat`: a morphism over `T` from a scheme locally of finite presentation
to a scheme locally of finite type over `T`, formally étale on affine charts around every point,
is étale and hence flat). Here `pZ` is smooth and `pullback.fst z W.hom` is locally of finite type
by base change.
