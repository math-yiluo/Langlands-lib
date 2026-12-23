# Identification of rational centralizers along a Levi triple

Module `Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersProof` proves
`Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersStatement` as the theorem
`Langlands.Endoscopy.Nonstandard.identifiedCentralizers`. The auxiliary results are in the
namespace `Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersProof`.

Let `T : LeviTriple A B` be a Levi triple over `F` with algebraic closure `K` in
characteristic zero. Let `X` be a regular toral point, and let `g`, `h` be geometric points
with `AtTorus A g Y X` and `AtTorus B h Z (T.lieMap X)`. The idea is the classical one:
Galois descent of the toral vectors that `g` and `h` reach. A centralizer direction `V` of `Y`
is moved by `g` to a toral vector `vec U`. The toral vector `vec (T.lieMap U)` is moved back by
`h⁻¹` to a Galois-fixed vector. So it comes from a unique rational vector `e V`, and `e V`
centralizes `Z`. The proof compares the Galois actions on the two tori through the Galois
compatibility of the triple. It does not use simple connectedness.

## Split pinnings

For a split pinning `p` of a group over a field:

- `conj_coord_uniform`: for every point `g` over a local algebra there is one Weyl group
  element `w` such that, whenever `adjoint g` carries a toral vector `toralVector p ξ` to a
  toral vector `toralVector p ζ`, the coordinates satisfy `coord ξ χ = coord ζ (w • χ)` for
  all characters `χ`. `Chevalley.cell_intertwining` gives a normalizer point `n` such that
  `n⁻¹ g` intertwines two torus points only when they agree. By
  `Chevalley.normalizer_action` and the Weyl group image of the normalizer (the private
  `normalizer_weyl`), `n⁻¹` acts on toral vectors through `w`. The private
  `equal_of_intertwining` then identifies the two toral vectors.
- `toralVector_lie_toralVector`: toral vectors commute (`GeometricLie.toral_bracket` with
  the weight-zero space).
- `toralVector_injective`: toral vectors determine the tangent vectors of the torus, because
  the inclusion of the torus is a monomorphism.

## Base change to the pinned torus

For Galois pinning data `d` with the toral vectors `vec d` of
`Weighted.DiagramLieCoverTorus`:

- `galPoint d σ U` is the Galois conjugate of a toral point. It is the `changePoint` of `U`
  under the Galois action of `σ` on characters and on coefficients.
- `vec_injective`, `vec_lie_vec`: `vec d` is injective and has commuting values.
- `exists_point`: every tangent vector of the torus has the coordinates of a toral point.
- `toral_of_lie`: a vector commuting with `vec d X` for regular `X` is a toral vector
  (`RegularToralCommutingProof.toral_of_lie_eq_zero`).
- `weyl_uniform`: for every point `m` there is `a ∈ leviWeyl _ Set.univ` such that
  `adjoint m (vec d U) = vec d U'` implies `U' = weylPoint a U`. The proof combines
  `conj_coord_uniform` with `StableToralClassProof.adjoint_transfer`.
- `galois_vec`: the Galois action on the Lie algebra carries `vec d U` to
  `vec d (galPoint d σ U)` (`galoisTwist_vector`).
- `fixed_iff`: `adjoint g⁻¹ (vec d U)` is fixed by `σ` exactly when
  `adjoint (σ(g) g⁻¹) (vec d U) = vec d (galPoint d σ U)`. The proof uses
  `adjoint_naturality` and `galois_vec`.
- `weyl_action`: if `adjoint m (vec d X) = vec d X'` with `X` regular, then one
  `a ∈ leviWeyl _ Set.univ` gives `X' = weylPoint a X` and
  `adjoint m (vec d U) = vec d (weylPoint a U)` for all `U`. By
  `DiagramInnerClassProof.toralRegular_weylPoint`, `X'` is regular. The vector
  `adjoint m (vec d U)` commutes with `vec d X'`, so it is toral by `toral_of_lie`.
  `weyl_uniform` then identifies it.
- `toral_of_commute`: if `g` moves a rational vector `Y` to `vec d X` with `X` regular, then
  `g` moves every rational vector commuting with `Y` to a toral vector.
- `exists_rational`: if `adjoint g⁻¹ (vec d U)` is fixed by all of `K ≃ₐ[F] K` and `K/F` is
  Galois, then `g` moves some rational vector to `vec d U`
  (`Lie.exists_lieKernelMapLinear_eq_of_fixed`).

## Comparison along the triple

- `lieMap_galois`: `T.lieMap (galPoint A.pin σ U) = galPoint B.pin σ (T.lieMap U)`. This
  follows from the Galois compatibility `T.galois`, `toralTransport_postcomp` and
  `DiagramCartanProof.transport_weylPoint`.
- `lieMap_weyl`: every `a ∈ leviWeyl A.datum Set.univ` has a partner
  `b ∈ leviWeyl B.datum Set.univ` with `T.lieMap (weylPoint a U) = weylPoint b (T.lieMap U)`
  (`exists_matching_lines`, `DiagramCartanProof.partner_first`).
- `weyl_eq_of_regular`: two elements of `leviWeyl D Set.univ` that agree on a regular toral
  point are equal (`toralRegular_free`; the Weyl group is finite by
  `Langlands.Ngo.finite_weylGroup`, and its order is a unit in characteristic zero).
- `atTorus_inv`: `AtTorus D g V U` gives `adjoint g⁻¹ (vec D.pin U)` as the extension of `V`.
- `fixed_iff_fixed`: under the hypotheses above, `adjoint g⁻¹ (vec A.pin U)` is fixed by `σ`
  exactly when `adjoint h⁻¹ (vec B.pin (T.lieMap U))` is. Since `Y` and `Z` are rational,
  `fixed_iff` and `weyl_action` give `a` and `b` with `galPoint σ X = weylPoint a X`,
  `galPoint σ (T.lieMap X) = weylPoint b (T.lieMap X)`, and `σ(g) g⁻¹`, `σ(h) h⁻¹` act on
  toral vectors through `a` and `b`. The partner `b'` of `a` from `lieMap_weyl` satisfies
  `weylPoint b' (T.lieMap X) = T.lieMap (galPoint σ X) = galPoint σ (T.lieMap X)`. The point
  `T.lieMap X` is regular, so `b = b'` by `weyl_eq_of_regular`. Both fixedness conditions
  then say `weylPoint a U = galPoint σ U`, the second after applying the injective map
  `T.lieMap`.

## Centralizer directions

For a diagram `D` and a point `g`:

- `atTorus_unique`, `rational_unique`: `AtTorus D g V U` determines `U` from `V`, and `V`
  from `U`.
- `mem_centralizer`: two rational vectors that `g` moves into the pinned torus commute.
- `atTorus_add`, `atTorus_smul`: `AtTorus D g` is compatible with sums and with scalars
  from `F`, acting on toral points through `Algebra.ofId F K`.
- `exists_toral`: if `g` moves `Y` to a regular toral vector, it moves every centralizer
  direction of `Y` into the torus.

## Proof of the theorem

`exists_partner` and `exists_partner_symm` combine `fixed_iff_fixed` with
`exists_rational`; the extension `K/F` is Galois by `IsAlgClosure.isGalois`. If `g` moves a rational `V` to `vec A.pin U`, then `h` moves some
rational `W` to `vec B.pin (T.lieMap U)`, and conversely.

`exists_identification` proves the conclusion of `IdentifiedCentralizersStatement`. By
`exists_toral` and `exists_partner` it chooses, for each centralizer direction `V` of `Y`,
the toral point `P V` with `AtTorus A g V (P V)` and a rational `Q V` with
`AtTorus B h (Q V) (T.lieMap (P V))`. By `mem_centralizer`, `Q V` lies in the centralizer of
`Z`. `Q` is `F`-linear by `atTorus_add`, `atTorus_smul` and the two uniqueness lemmas. It is
injective because `P V` and then `V` are determined by `Q V`. It is surjective because a
centralizer direction `W` of `Z` is moved by `h` to a toral vector
`vec B.pin (T.lieMap U)` (`exists_toral`; `T.lieMap` is bijective). Then
`exists_partner_symm` gives a rational `V` moved to `vec A.pin U`, which centralizes `Y` by
`mem_centralizer` and satisfies `Q V = W`. The isomorphism is
`LinearEquiv.ofBijective` of this map. Both sides of the final equivalence say `U = P V`, the
second after applying the injective maps `vec B.pin` and `T.lieMap`.

`identifiedCentralizers` applies `exists_identification`.
