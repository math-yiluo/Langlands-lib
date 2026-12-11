# Stable matching at a split place

The module `Langlands.Shimura.Unitary.HarrisClozelSplitPlaceMatching` (namespace
`Langlands.Shimura.HarrisClozel`) proves the stable matching predicate
`IsPlaceFactorStableMatching` (module `HarrisClozelRationalPlaceProduct`) of the Harris division
datum at a place `u` of the totally real field `E` that splits in the CM field `F`. With
`(E_u ⊗_E A)ˣ ≃ G(F_w) × G(F_{w'})` and `U(E_u) ≃ G(F_w)`, the function `φ ⊗ ψ` matches the
convolution `φ * (ψ ∘ c⁻¹)`, where `c : G(F_{w'}) ≃ G(F_w)` is the local component of the
involution. The proof transports the abstract exchange matching `isStableFibreMatching_exchange`
(module `HarrisClozelSplitStableMatching`) along these identifications.

## Setting

`D : CentralSimpleUnitaryData E F A n` is the Harris division datum: `E` totally real, `F` a CM
quadratic extension, `A` a central division algebra over `F` with the involution
`D.involution`. `G(F_w)` is `PlaceGroupPoints F divisionGroup (.inr w)`, the points of the unit
group scheme of `A` over the completion `F_w`. `v : FinitePlace E` (the Library's
`Langlands.Global.FinitePlace`) is split in `F`
(`hsplit : FiniteUnitary.IsSplitPlace E F v`), `w` is a place of `F` above `v` and
`w' = conjFinitePlace E w` is its conjugate. `(E_v ⊗_E A)ˣ` carries the module topology and
Borel σ-algebra of the `PlaceFactor` scoped instances (module `HarrisClozelRationalPlaceProduct`).
`placeFactorTwist D v` is `x ↦ σ_v(x)⁻¹`, `placeFactorPoint v a` is `1 ⊗ a`, and
`divisionLocalInvolutionContinuous D w : G(F_{w'}) ≃ₜ* G(F_w)` is the Library's local component
of the involution.

## Definitions

- `pairContinuousEquiv i j hij hcover : (∀ k, G k) ≃ₜ* G i × G j`: a product of topological
  groups over an index set covered by two distinct indices `i`, `j`.
- `splitFactorContinuousEquiv v w hsplit : (E_v ⊗_E A)ˣ ≃ₜ* G(F_w) × G(F_{w'})`. Its underlying
  map is the Library's `splitFactorPoints` (`splitFactorContinuousEquiv_apply`, by `rfl`).
- `splitUnitaryFactorEquiv D v w hsplit : G(F_w) ≃ₜ* U(E_v)`, where `U(E_v)` is the unitary
  subgroup `(D.involution.baseChange (v.adicCompletion E)).unitary` of `(E_v ⊗_E A)ˣ`. It is
  `fixedPointsContinuousEquiv` (module `HarrisClozelRationalPlaceProduct`) for the graph
  `exchangeGraph c` and the inclusion of the unitary group.

## Results

General lemmas:

- `commute_fst_of_commute s P hC`: for `s : B ≃* G₁ × G₂` (any `MulEquivClass`), if any two
  elements of `B` commuting with `P` commute with each other, then so do any two elements of `G₁`
  commuting with `(s P).1`.
- `isClosedEmbedding_orbit_of_isClosed_unitOrbit χ hχ p hS`: let `G` be a Hausdorff, locally
  compact, σ-compact topological group and `χ : G ≃* Bˣ` a group isomorphism onto the units of a
  topological ring `B` with `g ↦ (χ g : B)` continuous. If `{g⁻¹ (χ p) g | g ∈ Bˣ}` is closed in
  `B`, then the conjugacy orbit map `twistedOrbitFunction (MonoidHom.id G) p id` is a closed
  embedding.
- `finiteAlgebraUnits_topology`: the units of a finite-dimensional algebra over a Hausdorff,
  locally compact, second countable topological field, with the module topology, form a
  Hausdorff, locally compact, second countable space.
- `isClosed_unitOrbit_one_tmul a`: for a field `K` of characteristic zero, a Hausdorff topological
  field `P` over `K`, a finite-dimensional division algebra `A` over `K` and the module topology
  on `P ⊗_K A`, the set `{g⁻¹ (1 ⊗ a) g | g ∈ (P ⊗_K A)ˣ}` is closed.

At the split place:

- `splitFactorContinuousEquiv_twist`, `splitFactorContinuousEquiv_symm_twist`: the equivalence
  carries `placeFactorTwist D v` to the exchange twist `exchangeTwistHom c` with
  `c = divisionLocalInvolutionContinuous D w`.
- `continuous_placeFactorTwist_of_split`: `placeFactorTwist D v` is continuous.
- `splitUnitaryFactorEquiv_apply`: the unitary point of `g` is the inverse image of
  `exchangeGraph c g = (g, c⁻¹ g)`.
- `splitFactorContinuousEquiv_point ha`: for `a` in the unitary group of `D.involution`, the inverse
  image of `exchangeGraph c p₁` is `1 ⊗ a`, where `p₁` is the first coordinate of the image of
  `1 ⊗ a`.
- `divisionGroupPlace_topology w`: `G(F_w)` is Hausdorff, locally compact and second countable.
- `splitFactorContinuousEquiv_fst_chart`, `splitFactorPoint_chart_val`: in the chart
  `FiniteAlgebraUnits.affinePointsContinuousEquiv : G(F_w) ≃ₜ* (F_w ⊗_F A)ˣ`, the first coordinate
  of `x` is the `w`-component `PlaceTensor.placeUnitsEquiv v A x ⟨w, hw⟩`; for `x = 1 ⊗ a` its
  value is `1 ⊗ a`.
- `commute_splitFactorPoint hC`: if any two elements of `(E_v ⊗_E A)ˣ` commuting with `1 ⊗ a`
  commute with each other, then so do any two elements of `G(F_w)` commuting with `p₁`.
- `isClosedEmbedding_splitFactorPoint a`: the conjugacy orbit map of `p₁` in `G(F_w)` is a closed
  embedding.

Main theorem, `isPlaceFactorStableMatching_split ha hreg q u w hsplitu hm φ ψ hφ hψ hφc hψc`. Let
`A` be finite-dimensional over `E`, `a` a regular element (`hreg`) of the unitary group of
`D.involution` (`ha`), `q` a prime, `u` a place of `E` above `q`, split in `F` (`hsplitu`), and
`w` a place of `F` above `u`. Let `mG` be a Haar measure on `G(F_w)` and `mH` a Haar measure on
`G(F_{w'})` with `MeasurePreserving c mH mG`, and `φ : G(F_w) → ℂ`, `ψ : G(F_{w'}) → ℂ` continuous
with compact support. Write `s = splitFactorContinuousEquiv u w hsplitu` and
`eH = splitUnitaryFactorEquiv D u w hsplitu`. Then

`IsPlaceFactorStableMatching D ha hreg q u (Measure.map s.symm (mG.prod mH)) (Measure.map eH mG)
  (fun x => φ (s x).1 * ψ (s x).2)
  (fun x => Hecke.convolutionIntegral mG φ (ψ ∘ c.symm) (eH.symm x))`,

that is, the two functions match stably at `1 ⊗ a` for every point of the fibre, all
representatives and all conjugating elements.

## Proofs

`splitFactorContinuousEquiv` composes the Library's `PlaceTensor.placeUnitsContinuousEquiv`
(`(E_v ⊗_E A)ˣ ≃ₜ* Π_{w ∣ v} (F_w ⊗_F A)ˣ`), the inverse charts
`FiniteAlgebraUnits.affinePointsContinuousEquiv` at each place above `v`, and
`pairContinuousEquiv` for the two places `w`, `w'` given by
`FiniteUnitary.splitPlaceConjugatePair`. The twist lemmas are the Library's
`splitFactorPoints_involution_fst` and `splitFactorPoints_involution_snd`.

`splitFactorContinuousEquiv_point`: `1 ⊗ a` is fixed by the twist (`placeFactorTwist_point` of
module `HarrisClozelRationalPlaceProduct`), so
its image `X` is fixed by the exchange twist, i.e. `X.2 = c⁻¹ X.1` (the Library's
`exchangeTwist_fixed_iff`);
hence `X = exchangeGraph c X.1`.

`isClosedEmbedding_orbit_of_isClosed_unitOrbit`: the range of the orbit map is the preimage under
`g ↦ (χ g : B)` of the closed set; the Library's `isClosedEmbedding_twistedOrbitFunction_id`
concludes. `isClosed_unitOrbit_one_tmul`: the minimal polynomial of `a` over `K` is irreducible,
hence separable in characteristic zero, and `1 ⊗ a` is a root of its image over `P`; the Library's
`isClosedEmbedding_orbitalPoint_of_separable` makes the orbit map from the quotient by the
centralizer a closed embedding, and its range is the given set.

`finiteAlgebraUnits_topology`: the Library's `finiteDimensionalCoordinates` identifies the algebra
with `P^d`, and the Library's `finiteAlgebra_isOpenEmbedding_unitsVal` makes the units an open
subspace. `divisionGroupPlace_topology` applies this with `P = F_w` (locally compact by the
Library's `finiteCompletion_locallyCompactSpace`, second countable by
`finiteCompletion_secondCountableTopology`) and transfers along the chart.

`commute_splitFactorPoint`: if `x` commutes with `p₁`, then `(x, 1)` commutes with
`(p₁, p₂) = s (1 ⊗ a)`, so `s⁻¹ (x, 1)` commutes with `1 ⊗ a`; two such elements commute, and
applying `s` and taking first coordinates gives the claim (`commute_fst_of_commute`).

`isClosedEmbedding_splitFactorPoint`: in the chart, `p₁` is `1 ⊗ a ∈ (F_w ⊗_F A)ˣ`
(`splitFactorPoint_chart_val`, using `placeTensorEquiv_one_tmul` of module
`HarrisClozelRationalPlaceProduct`), whose orbit is closed by `isClosed_unitOrbit_one_tmul`.

`isPlaceFactorStableMatching_split`: `isStableFibreMatching_exchange` for `c`, the point `p₁` (with
`commute_splitFactorPoint` applied to `commute_placeFactorPoint` of module
`HarrisClozelRationalPlaceProduct`, and
`isClosedEmbedding_splitFactorPoint`) and its one-point representatives gives matching of
`(y ↦ φ y.1 · ψ y.2)` and `Hecke.convolutionIntegral mG φ (ψ ∘ c⁻¹)` on `G(F_w) × G(F_{w'})`.
These functions are rewritten as `(fun x => φ (s x).1 * ψ (s x).2) ∘ s⁻¹` and
`(fun x => Hecke.convolutionIntegral mG φ (ψ ∘ c⁻¹) (eH⁻¹ x)) ∘ eH`, and
`IsStableFibreMatching.of_equiv` (module `HarrisClozelStableMatchingTransport`) along `s⁻¹` and
`eH` gives matching for the data of `IsPlaceFactorStableMatching`, for any fibre point,
representatives and conjugating elements. Its compatibility hypotheses are
`splitFactorContinuousEquiv_symm_twist`, `splitFactorContinuousEquiv_point`,
`splitUnitaryFactorEquiv_apply` and `continuous_placeFactorTwist_of_split`. The topological
hypotheses on `(E_u ⊗_E A)ˣ` come from `G(F_w) × G(F_{w'})` through `s`.

## Scope

- Only places `u` above a prime `q` that split in `F` are treated; inert places are not.
- Only regular `a` in the unitary group of `D.involution`, and only tensors `φ ⊗ ψ` of continuous
  compactly supported functions; the unitary-side function is the convolution transported to
  `U(E_u)` by `splitUnitaryFactorEquiv`.
- The measures are those carried from `mG × mH` and `mG`, with `c` carrying `mH` to `mG`.

## Origin

Clozel (1991, §4.3, (4.14), and §4.4, (4.15)(i), printed p. 125) defines stable twisted orbital
integrals and calls local functions associated when they equal the stable orbital integrals on the
unitary group; `IsPlaceFactorStableMatching` models this equality at one place of `E`. Clozel
(1991, §4.4, printed p. 128) takes, at a finite place `v` split as `w'`, `w''`, the functions
`φ_v = φ_{w'} ⊗ φ_{w''}` and `f_v = φ_{w'} * φ_{w''}` (convolution product) and states that the
usual computation shows that they are associated. The main theorem is this statement for the
Harris division datum, with the convolution taken through the local component of the involution;
its proof is derived from the abstract exchange computation `isStableFibreMatching_exchange`.
