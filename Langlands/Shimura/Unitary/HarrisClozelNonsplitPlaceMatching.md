# Stable matching of the Harris division datum at a nonsplit place

The module `Langlands.Shimura.Unitary.HarrisClozelNonsplitPlaceMatching` (namespace
`Langlands.Shimura.HarrisClozel`) treats a finite place `v` of the totally real field `E` that does
not split in the CM field `F` and at which the unitary datum `D` is quasi-split. It identifies the
local algebra `E_v ⊗_E A` with its involution with the matrix model `M_n(F_w)` with
`X ↦ J c(X)ᵀ J`, where `w` is the unique place of `F` above `v` and `c` the conjugation of
`F_w / E_v`. Along this identification it carries Clozel's association of functions in the matrix
model (the Library's `Langlands.Shimura.ClozelPadicPlace.IsAssociated`, module
`Shimura/Unitary/HarrisClozelPadicNonvanishing`) to the stable matching predicate
`IsPlaceFactorStableMatching` of the datum at `v` (module `HarrisClozelRationalPlaceProduct`).

## Setting

`E` is a totally real number field, `F` a CM field that is a quadratic extension of `E`, and `A` a
central division algebra over `F` with the scalar towers over `ℚ`, `E` and `F` of the Harris
division datum. `D : CentralSimpleUnitaryData E F A n` carries an involution of the second kind
`D.involution`. For a finite place `v` of `E`, `placeAbove F v` is a place of `F` above `v` (the
Library's, module `Global/AdelicFunctoriality/LocalDegree`), `F_w` is its completion
`FiniteCompletion F (placeAbove F v).val`, and `GeneralLinear n F_w` is `GL_n(F_w)`. The local
algebra `E_v ⊗_E A` and its unit group carry the topologies of the scoped `PlaceFactor` instances
(module `HarrisClozelRationalPlaceProduct`); `placeFactorTwist D v` is `g ↦ σ_v(g)⁻¹` for the base
change `σ_v` of `D.involution` to `E_v`, and `placeFactorPoint v a` is the unit `1 ⊗ a`.

The hypotheses at `v` are `hu : ¬ IsSplitPlace E F v` (the place does not split in `F`) and
`hqs : IsQuasiSplitAt D.toSecondKindInvolution n v` (module `Shimura/Unitary/FiniteModels`): there
is an isomorphism of `E_v ⊗_E A` with `M_n(E_v ⊗_E F)` that sends the center `E_v ⊗_E F` to
scalar matrices and carries the local involution to `maxWittAdjoint`, the adjoint for the Gram matrix `maxWittGram`
with entries `1` where `i.rev = j` and `0` elsewhere.

## Definitions

- `nonsplitConj v hu : F_w ≃ₐ[E_v] F_w`: the conjugation of `F_w / E_v`, the extension of the
  conjugation `cmConjugation E F` to the completion at the unique place above `v` (the Library's
  `uniquePlaceCompletionAutEquiv`, module `Global/AdelicFunctoriality/UniquePlaceCompletion`).
- `nonsplitPlaceChart D v hu hqs : E_v ⊗_E A ≃ₐ[E_v] M_n(F_w)`: a chart given by `hqs` (chosen),
  followed by the evaluation `nonsplitCompletionCenterEquiv v hu : E_v ⊗_E F ≃ F_w` of the
  completed center at `w` (module `Shimura/Unitary/NonsplitCompletionChart`), applied entrywise.
- `nonsplitPlaceUnitsEquiv D v hu hqs : GL_n(F_w) ≃ₜ* (E_v ⊗_E A)ˣ`: the inverse of the chart on
  units, as an isomorphism of topological groups.
- `nonsplitPlaceUnitaryEquiv D v hu hqs`: the induced isomorphism of topological groups from the
  unitary group of `quasiSplitInvolution n (nonsplitConj v hu) _` (the Library's
  `X ↦ J c(X)ᵀ J`, with `J` the antidiagonal matrix) to the unitary group of the base change of
  `D.involution` to `E_v`, obtained from `fixedPointsContinuousEquiv` (module
  `HarrisClozelRationalPlaceProduct`).

## Results

- `mapMatrix_maxWittGram Z`: an isomorphism `Z : C ≃ₐ[R] L` applied entrywise carries
  `maxWittGram C n` to the antidiagonal matrix `antidiagonal n` of `L`.
- `mapMatrix_maxWittAdjoint Z s c hc hZ M`: if `Z : C ≃ₐ[R] L` intertwines an involution `s` of
  `C` with an automorphism `c` of `L` satisfying `c ∘ c = id`, then `Z` applied entrywise carries
  `maxWittAdjoint s n M` to `quasiSplitInvolution n c hc (Z M)`.
- `nonsplitConj_centerEquiv`: `nonsplitCompletionCenterEquiv` carries the local conjugation of
  `E_v ⊗_E F` to `nonsplitConj`. `nonsplitConj_involutive`: `nonsplitConj` is an involution.
  `nonsplitConj_ne_refl`: it is not the identity.
- `nonsplitPlaceChart_involution`: the chart carries the base change of `D.involution` to
  `quasiSplitInvolution n (nonsplitConj v hu) _`. `nonsplitPlaceChart_center`: it carries
  `1 ⊗ k` for `k ∈ F` to the scalar matrix of the image of `k` in `F_w`.
- `nonsplitCompletion_isModuleTopology`: `F_w` has the module topology over `E_v`.
  `continuous_nonsplitPlaceChart`, `continuous_nonsplitPlaceChart_symm` (assuming
  `FiniteDimensional E A`): the chart and its inverse are continuous.
- `nonsplitPlaceUnitsEquiv_val`, `nonsplitPlaceUnitsEquiv_symm_val`: the units isomorphism and its
  inverse are the chart on underlying elements. `nonsplitPlaceUnitsEquiv_twist`: it carries
  `g ↦ σ(g)⁻¹` for `σ = quasiSplitInvolution n (nonsplitConj v hu) _` to `placeFactorTwist D v`.
  `nonsplitPlaceUnitaryEquiv_apply`: the unitary isomorphism is the units isomorphism on
  underlying units.
- `isRegularSemisimple_nonsplitPlacePoint hreg`: for `a ∈ Aˣ` regular (`IsRegular F A a`, the
  reduced characteristic polynomial is separable), the image of `1 ⊗ a` in `GL_n(F_w)` is
  regular semisimple (`IsRegularSemisimple`, separable characteristic polynomial).
- `continuous_placeFactorTwist D v` (assuming `FiniteDimensional E A`): the twist
  `placeFactorTwist D v` of `(E_v ⊗_E A)ˣ` is continuous, for any finite place `v`.
- `isPlaceFactorStableMatching_nonsplit ha hreg q v hv hqsv hA` (assuming
  `FiniteDimensional E A`): let `a ∈ Aˣ` be unitary for `D.involution` (`ha`) and regular
  (`hreg`), and `v` a place of `E` above the prime `q` with `hv : ¬ IsSplitPlace E F v` and
  `hqsv : IsQuasiSplitAt D.toSecondKindInvolution n v`. Let `GL_n(F_w)` carry a Borel
  σ-algebra, `μG` and `μU` be Haar measures on `GL_n(F_w)` and on the unitary group of
  `σ = quasiSplitInvolution n (nonsplitConj v hv) _`, and `φ`, `f` functions on these groups
  with `hA : IsAssociated σ μG μU φ f`. Then
  `IsPlaceFactorStableMatching D ha hreg q v (map eG μG) (map eH μU) (φ ∘ eG.symm)
  (f ∘ eH.symm)` holds, where `eG = nonsplitPlaceUnitsEquiv D v hv hqsv` and
  `eH = nonsplitPlaceUnitaryEquiv D v hv hqsv`.

## Proof

- `mapMatrix_maxWittAdjoint` rewrites `maxWittAdjoint` by the Library's `maxWittAdjoint_formula`
  as `G (s(M))ᵀ G` with `G = maxWittGram`, maps `G` to `J` by `mapMatrix_maxWittGram`, and
  compares entries using `Z ∘ s = c ∘ Z`.
- `nonsplitConj_centerEquiv` is the Library's `nonsplitCompletionCenterEquiv_conjugation`;
  involutivity follows from that of the local conjugation, and `nonsplitConj_ne_refl` from the
  Library's `exists_localConjugation_ne`.
- `nonsplitPlaceChart_involution` combines the second condition of `hqs` with
  `mapMatrix_maxWittAdjoint` and `nonsplitCompletionCenterEquiv_conjugation`;
  `nonsplitPlaceChart_center` combines the first condition with `localCenterMap_tmul` and
  `completedCenterMap_tmul`.
- Continuity: `E_v` is a nontrivially normed field and `F_w` is finite dimensional over it
  (`FiniteExtension.local_finite`), so `F_w` and `M_n(F_w)` have the module topology, and
  `E_v`-linear maps between modules with the module topology are continuous. On units, the
  Mathlib's `Continuous.units_map` applies.
- `nonsplitPlaceUnitsEquiv_twist` is `nonsplitPlaceChart_involution` applied to `g⁻¹`.
- `isRegularSemisimple_nonsplitPlacePoint`: by the Library's
  `reducedCharpoly_eq_of_centerCompatibleChart` (module
  `Shimura/Unitary/SplitSymmetricCondition`), applied to the surjective chart, which is
  compatible with the center by `nonsplitPlaceChart_center`, the characteristic polynomial of the
  image of `1 ⊗ a` is the image of the reduced characteristic polynomial of `a`; separability is
  preserved under the map of coefficients.
- `continuous_placeFactorTwist`: the base change of the involution is `E_v`-linear, hence
  continuous for the module topology, and `Units.continuous_iff` gives continuity of the twist.
- `isPlaceFactorStableMatching_nonsplit`: given a point `y₂` of the fibre over `1 ⊗ a` and
  representatives `rD₂`, `rU₂`, `gU₂` on the side of `D`, set `p = eG⁻¹(1 ⊗ a)`. The twist,
  base point and inclusion of the unitary group are transported by `eG` and `eH`
  (`nonsplitPlaceUnitsEquiv_twist`, `nonsplitPlaceUnitaryEquiv_apply`), which give in the
  matrix model that `θ(g) = σ(g)⁻¹` is an involution, that `p` is `θ`-fixed, and, from
  `commute_placeFactorPoint`, that the centralizer of `p` is commutative. The point `eG⁻¹ y₂` lies
  in the fibre over `p` (`mem_twistedNormFibre_map_iff`), and the representatives are carried to
  the model by `mapFibreRepresentatives`, `mapStableRepresentatives` and
  `mapStableRepresentatives_conj` (module `HarrisClozelStableMatchingTransport`). Since `p` is
  regular semisimple (`isRegularSemisimple_nonsplitPlacePoint`),
  `isStableFibreMatching_of_isAssociated` (module `HarrisClozelAssociatedStableMatching`) gives
  the stable matching of `φ` and `f` in the model. Writing `φ = (φ ∘ eG⁻¹) ∘ eG` and
  `f = (f ∘ eH⁻¹) ∘ eH`, `IsStableFibreMatching.of_equiv` (module
  `HarrisClozelStableMatchingTransport`) carries it to the data of `D` with the given point and
  representatives, for the image measures. The topological hypotheses of `of_equiv` hold:
  `(E_v ⊗_E A)ˣ` is Hausdorff, locally compact and second countable by `finiteAlgebraUnits_topology`
  (module `HarrisClozelSplitPlaceMatching`), and the twist is continuous.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991), Section 4.4, (4.15)(i), printed p. 125: at a place where the
unitary group is quasi-split, functions on `GL_n` and on the unitary group are associated when
their stable orbital integrals match; Clozel works directly with the quasi-split unitary group of
the hermitian form `J`. This module transports that notion, through the quasi-split chart of the
datum at `v`, to the form of matching used for the division datum; the transport is internal to
the Library and is not stated separately by Clozel.

## Scope

- Only places `v` that do not split in `F` and at which the datum is quasi-split
  (`IsQuasiSplitAt`); the chart is a chosen one, and the measures on the side of `D` are the
  images of `μG` and `μU` under the chart.
- The module does not construct associated functions; `hA` is a hypothesis. The Library's
  statement `HarrisClozelTwistedTraceNonvanishing` (module
  `Shimura/Unitary/HarrisClozelPadicNonvanishing`) asserts, for quadratic extensions of
  nonarchimedean local fields of characteristic zero, the existence of associated functions with a
  nonvanishing twisted trace; it is stated there, not proved, and applying it to `F_w / E_v`
  requires local-field structures on these completions that this module does not construct.
