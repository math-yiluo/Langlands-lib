# Special-torus lifts of the centralizer building present the same point

Module `Langlands.Geometry.Building.KPCentralizerApartmentLiftComparison`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field and `K = UnramifiedClosure F`. `P : ParahoricBuildingData G`
consists of building data over `F` for a connected reductive group `G`, with maximal split
torus `S` and centralizer `Z = Z_G(S)`. `PZ = P.centralizerParahoricBuilding` is the
corresponding building data of `(Z, S)` (module `KPMinimalCongruentCentralizer`), and
`x₀ = P.centralizerBuildingPoint` is a point of its apartment.

A special torus `t : PZ.UnramifiedComparisonTorus` is an `F`-torus `T` of `Z` containing `S`
whose base change `T_K` is a maximal split torus of `Z_K`. A lift `L : t.ApartmentLift`
(module `KPUnramifiedApartmentLift`) consists of an apartment class `L.apartment` of
valuations of the root datum of `(Z_K, T_K)` satisfying V 6 for the order of `K`, a
centralizer datum, a map `L.e` from the apartment of `PZ` to the apartment of
`L.apartment` whose values are fixed by `Gal(K/F)` (`L.fixed`), compatibility of field
restriction (`L.restrict`), and equivariance under the normalizer `N_Z(S)(F)`
(`L.normalizer`). `L.buildingData` is the resulting building data over `K` for `Z_K`.

## Main results

In namespace `Langlands.Geometry.Building.KPApartmentData`:

- `galoisQuotientAction_inv_smul_transport`. Let `e : T_K ≅ T'_K` and `g ∈ G(K)` satisfy
  `h : i_K ≫ (innerIso g) = e ≫ j_K`, and let `D'` be the transport of the apartment class
  `D` along `(e, innerIso g, h)` (hypothesis `hDE`). If `D` and `D'` are `Gal(K/k)`-stable
  and `p` is a `Gal(K/k)`-fixed point of the reduced building of `D`, then `g⁻¹` times the
  transport of `p` (`D.reducedBuildingTransportEquiv`, followed by the cast along `hDE`) is a
  `Gal(K/k)`-fixed point of the reduced building of `D'`.

In namespace `Langlands.Geometry.Building.ParahoricBuildingData`:

- `centralizer_s_isCentral`: the inclusion `S → Z` is central.
- `centralizerParahoricBuilding_relativeRoots`: `(Z, S)` has no relative roots.
- `centralizerParahoricBuilding_normalizerPoints`: every point of `Z(F)` normalizes `S`
  (`normalizerPoints PZ.i = ⊤`).
- `eq_centralizerBuildingPoint`: every point of the apartment of `PZ` is `x₀`.
- `centralizerLift_galoisStable`: the apartment class of a lift is `Gal(K/F)`-stable.
- `centralizerLift_eq_e_of_fixed`: `L.e x₀` is the only `Gal(K/F)`-fixed point of the
  apartment of `L.apartment`.
- `centralizerLift_smul_apartmentMap`: every `z ∈ Z(F)` fixes the image `[L.e x₀]` of
  `L.e x₀` in the reduced building of `L`.
- `centralizerLift_apartmentMap_fixed`: `[L.e x₀]` is fixed by the action of `Gal(K/F)` on
  the reduced building.
- `centralizerLift_galoisFixed_eq`: `[L.e x₀]` is the only `Gal(K/F)`-fixed point of the
  reduced building of `L`.
- `centralizerLift_isSameBuildingPoint`: for lifts `L` and `L'` of possibly different special
  tori, `L.buildingData.IsSameBuildingPoint L'.buildingData (L.e x₀) (L'.e x₀)`. That is,
  there are `g ∈ Z(K)` and `e : T_K ≅ T'_K` with
  `L.buildingData.i ≫ innerIso g = e ≫ L'.buildingData.i` such that the building comparison
  along `(e, innerIso g)` sends `[L.e x₀]` to `g · [L'.e x₀]`.

## Proofs

**Transport of fixed points** (`galoisQuotientAction_inv_smul_transport`). After
substituting `D' = D.transport e (innerIso g) h`, `exists_galoisFixed_conjugate_preimage`
(module `ConjugateApartmentGaloisComparison`) gives a `Gal(K/k)`-fixed point `q` of the
reduced building of `D'` whose image under the conjugate-building equivalence is `p`. This
equivalence sends `q` to `g` times the inverse transport of `q`. Since the transport is
equivariant through `innerIso g` (`reducedBuildingTransportEquiv_smul`), and `innerIso g`
acts on `K`-points by conjugation by `g` (`rationalPoints_map_innerIso`), this gives
`q = g⁻¹ · τ(p)` for the transport `τ`, so `g⁻¹ · τ(p)` is fixed.

**The centralizer building data.** The factor `S → Z` of `P.i` through `Z` is the torus
centralizer factor `torusCentralizerFactor`, which is central
(`isCentral_torusCentralizerFactor`). A root of `(Z, S)` restricts to zero on the central
torus `S` (`root_restrict_eq_zero_of_isCentral`), while relative roots are nonzero, so there
are no relative roots. Since `S` is central, its centralizer in `Z` is all of `Z`
(`isCentral_iff_torusCentralizer_eq_top`), so `Z(F)` is contained in the normalizer of `S`.
An apartment with no relative roots is a subsingleton
(`subsingleton_apartment_of_relativeRoots_eq_empty`), which gives
`eq_centralizerBuildingPoint`.

**Galois stability** (`centralizerLift_galoisStable`). By `galoisStable_iff_equipollent` it
suffices that `σ(L.e x₀)` is equipollent to `L.e x₀` for each `σ`, and `L.fixed` gives
equality.

**Uniqueness of the fixed apartment point** (`centralizerLift_eq_e_of_fixed`).
`unramifiedValuationDescent` for `(Z, S, T)` and the class of `L` gives an apartment class
`DS` for `(Z, S)` whose members are exactly the field restrictions `φ x` of the fixed points
`x` of the apartment of `L`, with `φ` injective on fixed points. Since `(Z, S)` has no
relative roots, `DS` has the single member `constantTop`
(`carrier_eq_singleton_of_relativeRoots_eq_empty`). So every fixed `x` has
`φ x = φ (L.e x₀)`, and injectivity gives `x = L.e x₀`.

**Action of `Z(F)`** (`centralizerLift_smul_apartmentMap`). Every `z ∈ Z(F)` lies in the
normalizer of `S`, so `L.normalizer` gives `[L.e (z · x₀)] = z · [L.e x₀]`, and
`z · x₀ = x₀` by `eq_centralizerBuildingPoint`.

**The fixed point of the reduced building** (`centralizerLift_apartmentMap_fixed`,
`centralizerLift_galoisFixed_eq`). The action of `σ` on the image of an apartment point is
the image of `σ` applied to that point (`galoisQuotientAction_apartmentMap`), so `L.fixed`
shows that `[L.e x₀]` is fixed. Conversely, `unramifiedGaloisFixedBuildingPoint` writes a
fixed point `y` as `z · [x]` with `z ∈ Z(F)` and `x` a fixed apartment point. Then
`x = L.e x₀` by `centralizerLift_eq_e_of_fixed`, and `z` fixes `[L.e x₀]`.

**Two lifts** (`centralizerLift_isSameBuildingPoint`). `maximalSplitTorusConjugacy` over `K`
gives `g ∈ Z(K)` and `e : T_K ≅ T'_K` with `i_K ≫ innerIso g = e ≫ i'_K`. By
`transport_apartment_eq` (module `IntegerValuationBuildingComparison`), the transport of the
class of `L` along `(e, innerIso g)` is the class of `L'`. By
`galoisQuotientAction_inv_smul_transport`, `g⁻¹ · τ([L.e x₀])` is a fixed point of the
reduced building of `L'`, so it equals `[L'.e x₀]` by `centralizerLift_galoisFixed_eq`. The
building comparison of `IsSameBuildingPoint` is the cast transport `τ`, so
`τ([L.e x₀]) = g · [L'.e x₀]`.
