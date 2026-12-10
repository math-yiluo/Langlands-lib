# Elements trivial at finitely many places of an adelic cover

The module `Langlands.Covering.KazhdanPatterson.AdelicSemilocalVanishing` gives the semilocal
forms of the modules `AdelicPlaceDensity` and `AdelicPlaceVanishing`: a finite set `S` of places
replaces the single place there. Let `σ` send each rational point `γ` of `GL_r` over a number
field `K` to an element of the adelic cover over `γ`. Then a continuous function `φ` on the cover
with `φ (σ γ * e) = φ e` vanishes identically if it vanishes on every element whose base
coordinates at all places of `S` are `1`. The proof is the one-place proof with weak approximation
at the finitely many places of `S` in place of density at one place.

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.2, pp. 125–127) prove
part (b) of their Theorem II.2.5 with `S` the finite set of places `v` with `|n|_v < 1`. On
p. 126 they form `V_cusp^S = ∑_w (T_w ⊗ V^{S ∪ {w}})`, the sum of these subspaces of `V^S` over
the nonarchimedean places `w ∉ S`. On p. 127 they form the subspace `U_𝔸 = U_S ⊗ V_cusp^S` of
`V_θ`, which is stable under the covered adelic mirabolic group `P̃_𝔸` times the covered center
`Z̃_𝔸`. The Fourier expansion gives the value at the identity, `θ(I, J(u)) = θ(J(u)) = 0`, for
every `u ∈ U_𝔸`. Since `U_𝔸` is stable under `P̃_𝔸 Z̃_𝔸`, the function `g ↦ θ(g, J(u))` on the
rational quotient `G_K \ G̃_𝔸` vanishes on its subset `P_K Z_K \ P̃_𝔸 Z̃_𝔸`. That subset is "dense
in the sense above" (p. 127). This refers to the density step in the proof of part (a) (p. 125).
There `S` is a different finite set of places, chosen on pp. 123–124: it contains all archimedean
places and at least one nonarchimedean place. It is also large enough that Kneser's strong
approximation theorem applies and that the ring of `S`-integers is a principal ideal domain. For
that `S`, the product of the `S`-arithmetic group `Γ_S` with the covered groups `P_S` and `Z_S` is
dense in the covered group `G_S`. Hence `θ(g, J(u)) = 0` for all `g`.

This module proves a density and vanishing statement of the same kind, for an arbitrary finite
set `S` of places and the elements whose base coordinates are trivial at all places of `S`. It
also defines the subgroup `kpPlacesMirabolicPreimage D S` of the elements over `P_S · G^S`, where
`P_S` is the product of the mirabolic subgroups at the places of `S` and `G^S` the adelic group
away from `S`. Neither is displayed in the
source; they are the semilocal forms of the Library's one-place results. The source's Fourier
argument is not formalized here. The published theorem
`Langlands.Covering.GenuineAutomorphic.CompatibleBorelLift.eq_zero_of_cuspidalPiece` (module
`Langlands.Covering.GenuineCuspidalWhittaker.LocalCuspidalPiece`) is a conditional vanishing
result for an arbitrary subgroup `H` of the cover; the last section explains how it can supply the
premise of the vanishing theorem of this module.

## Restricted products of local covers

The declarations of this section are in the namespace
`Langlands.KazhdanPatterson.RestrictedProductCocycleData`. Let `D` be the data of a restricted
product of local covers `(D.localCocycle i).Extension` of groups `G i` with respect to subgroups
`K i`, and `D.cocycle.Extension` its adelic cover (module `AdelicCocycle`). Let `S` be a finite set
of indices.

- `finsetExtend D S x`, for `x : ∀ i : S, (D.localCocycle i).Extension`, is the family equal to
  `x i` at the indices of `S` and to `1` elsewhere (`finsetExtend_of_mem`,
  `finsetExtend_of_notMem`).
- `finsetLocalCovers D S` is `finsetExtend D S` as a monoid homomorphism into the restricted
  product `D.RestrictedLocalCovers`. The family lies in the lifted levels outside the finite set
  `S`.
- `finsetEmbedding D S = D.coverMap.comp (finsetLocalCovers D S)` is the homomorphism from
  `∀ i : S, (D.localCocycle i).Extension` to the adelic cover that extends each family by `1`
  outside `S` and passes to the adelic central quotient. It need not be injective: a family of
  elements of the central subgroups `A` of the local covers whose product in `A` is one, for
  instance `a ≠ 1` and `a⁻¹` at two indices of `S`, lies in its kernel. Its base coordinate at `i ∈ S` is the projection of
  the `i`-th entry (`placeCoordinate_finsetEmbedding`); the density argument below uses only this
  identity and continuity.
- `continuous_finsetEmbedding`: if the lifted levels are open at almost all indices, then
  `finsetEmbedding D S` is continuous for the adelic topology. Proof: as for
  `continuous_localEmbedding`, the map factors through the restricted product with respect to the
  principal filter of the complement of `S`. On that product it is continuous coordinate by
  coordinate, each coordinate being an evaluation or constant. The inclusion into the restricted
  product over the cofinite filter and the open quotient map `D.coverMap` are continuous.
- `dense_setOf_forall_placeCoordinate_mem`: assume the lifted levels are open at almost all
  indices and the projections of the local covers at the indices of `S` are open maps. Then for
  every dense subset `T` of `∏_{i ∈ S} G i` the set of elements `e` with
  `(D.placeCoordinate i e)_{i ∈ S} ∈ T` is dense. Proof: apply
  `Langlands.dense_setOf_mem_of_map_mul` (module `AdelicPlaceDensity`) with
  `c e = (D.placeCoordinate i e)_{i ∈ S}`, `j = finsetEmbedding D S`, and `p` the product of the
  projections. The map `p` is open, as a finite product of open surjective maps (`IsOpenMap.piMap`).
  The identity `c (e * j x) = c e * p x` holds because the base coordinates are homomorphisms.

## Weak approximation

The declarations of this section are in the namespace `Langlands.KazhdanPatterson`. Places of a
number field `K` are the elements of `KTheory.NumberFieldPlace K`, and `KTheory.placeCompletion K v`
is the completion at `v`: for a finite place `p`, the completion for `adicAbv K p`; for an infinite
place `w`, `w.Completion`.

- `kpPlaceAbv v` is the absolute value of `K` at the place `v`: `adicAbv K p` at a finite place
  `p`, and `w.1` at an infinite place `w`. Each is nontrivial (`kpPlaceAbv_isNontrivial`), and
  distinct places have inequivalent absolute values (`eq_of_kpPlaceAbv_isEquiv`). These facts come
  from `Langlands.Global.AdelicFunctoriality.finiteAdicAbv_isNontrivial`,
  `finiteAdicAbv_isEquiv_iff`, `finiteAdicAbv_not_isEquiv_infinitePlace` and Mathlib's
  `NumberField.InfinitePlace.eq_iff_isEquiv`.
- `kpPlace_exists_denseRange_coe`: the completion at `v` receives a continuous map with dense
  range from `WithAbs (kpPlaceAbv v)` that extends the inclusion of `K`. This map is the
  inclusion into the completion.
- `kpNumberField_denseRange_algebraMap_pi`: for every finite set `S` of places, `K` is dense in
  `∏_{v ∈ S} K_v`. Proof: Mathlib's abstract weak approximation theorem
  `AbsoluteValue.denseRange_algebraMap_pi` for the nontrivial, pairwise inequivalent absolute
  values `kpPlaceAbv v` (`v ∈ S`), followed by the product of the dense inclusions into the
  completions (`DenseRange.piMap`).
- `kpNumberField_denseRange_generalLinear_map_pi`: `GL_r(K)` is dense in `∏_{v ∈ S} GL_r(K_v)`, by
  `Langlands.Global.denseRange_generalLinear_of_denseDiagonal`.

Unlike `Langlands.Global.rationalGLWeakApproximation`, these statements use the completions
`KTheory.placeCompletion K v` of the adelic covers of Kazhdan and Patterson and allow archimedean
places in `S`.

## The adelic covers with the tame levels

Let `D` be restricted product data for `GL_r` over `K` with the tame levels (`adelicTameLinearLevel`
for `kpNumberFieldTamePlaces n`), as in `AdelicPlaceDensity`. Assume the lifted levels are open at
almost all places and, at the places of `S`, the projections of the local covers are open maps.

- `kpNumberField_dense_setOf_exists_forall_placeCoordinate_rational_mul_eq_one`: for every map `σ`
  sending a rational point `γ` to an element over `γ`, the elements `e` such that `σ γ * e` has
  trivial base coordinate at every place of `S` for some rational `γ` form a dense set. Proof: by
  weak approximation the elements whose coordinates at `S` are the images of one rational `δ` are
  dense. For such `e`, `σ δ⁻¹ * e` has coordinate `δ⁻¹ δ = 1` at each `v ∈ S`, because the
  coordinate of `σ δ⁻¹` at `v` is the image of `δ⁻¹`
  (`placeCoordinate_eq_of_kpNumberFieldAdelicProjection_eq_rational`).
- `kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one_of_finset`: a continuous function `φ` on
  the cover with `φ (σ γ * e) = φ e` that vanishes on the elements with trivial base coordinates at
  every place of `S` vanishes identically. Proof: `φ (e) = φ (σ γ * e) = 0` on the dense set above,
  and `φ` is continuous (`Continuous.ext_on`). For a set `S` with one place this is
  `kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one` of `AdelicPlaceVanishing`.

## The mirabolic preimage at finitely many places

For the covers of `GL_{r+1}`, `kpPlacesMirabolicPreimage D S` is the intersection over `v ∈ S` of
`kpPlaceMirabolicPreimage D v` (module `AdelicPlaceVanishing`). It is the subgroup of the elements
whose base coordinate at every place of `S` lies in the mirabolic subgroup of `GL_{r+1}(K_v)`
(last row `(0, …, 0, 1)`), with no condition at the other places. It lies over `P_S · G^S`.

- `mem_kpPlacesMirabolicPreimage`: membership means membership at every place of `S`;
  `kpPlacesMirabolicPreimage_le`: the subgroup lies in the mirabolic preimage at each `v ∈ S`.
  Together with `exists_eq_mul_localEmbedding_of_mem_kpPlaceMirabolicPreimage`, every element is
  an element with trivial coordinate at a chosen `v₀ ∈ S` times the image of an element of the
  local cover at `v₀` over a mirabolic matrix.
- `mem_kpPlacesMirabolicPreimage_of_forall_placeCoordinate_eq_one`: the elements with trivial
  coordinates at all places of `S` belong to it.
- `mem_kpPlacesMirabolicPreimage_of_mem_upperUnipotent` and
  `mem_kpPlacesMirabolicPreimage_of_isMir`: it contains the elements over adelic upper
  unitriangular matrices and over rational matrices whose last row is that of the identity.

These lemmas supply the subgroup hypotheses `hH`, `hHs` and `hHdec` of
`CompatibleBorelLift.eq_zero_of_cuspidalPiece` for `H = kpPlacesMirabolicPreimage D S` and a place
`v₀ ∈ S`; for `hHdec`, an element with trivial base coordinate at `v₀` commutes with the image of
the local cover at `v₀` (`AdelicPlaceVanishing`). That theorem is a conditional vanishing result.
Assume its remaining hypotheses: the representation `ρ` of the local cover at `v₀` on `V`, the
map `T` into functions on the cover that is continuous, left invariant under the lift of the
rational points and right equivariant, and a subspace `W` that is a cuspidal piece at `v₀`. If
the Whittaker coefficient of every `T x` vanishes on `H`, then `T w` vanishes on `H` for every
`w ∈ W`. This supplies the premise of
`kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one_of_finset`, because `H` contains the
elements with trivial base coordinates at all places of `S`, and that theorem then gives `T w = 0`.
This is a derived route to the conclusion of the vanishing passage of Kazhdan and Patterson
(p. 127), not a formalization of their Fourier expansion; the module states no theorem combining
the two results.
