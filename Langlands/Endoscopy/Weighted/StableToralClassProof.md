# Rational Lie elements in a geometric toral class: proof

Module `Langlands.Endoscopy.Weighted.StableToralClassProof` proves
`Langlands.Endoscopy.Weighted.StableToralClassStatement` (module
`Langlands.Endoscopy.Weighted.StableToralClass`) as the theorem
`Langlands.Endoscopy.Weighted.stableToralClassRational`.

The proof derives the statement from
`Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitRationalStatement`, which says that a
Galois-stable regular toral orbit of a quasi-split group has a rational point (Kottwitz,
*Transfer factors for Lie algebras*, 1999, §4.3). The theorem
`StableToralClassProof.stableToralClass_of` proves this implication.
`stableToralClassRational` applies it to the Library proof
`Langlands.Endoscopy.Weighted.quasiSplitRegularLieOrbitRational` (module
`Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitProof`). The lemmas below are in the
namespace `Langlands.Endoscopy.Weighted.StableToralClassProof`.

Throughout, `F` has characteristic zero, `K` is an algebraic closure, `d` is a Galois pinning of
`G` with split maximal torus `T` of `G_K`, and for `t ∈ Lie(T)(K)` the coordinates
`coord t χ` are the `ε`-coefficients of the character values `χ(t)`; the image of `t` in
`Lie(G)(K)` is written `E(t)`.

## Split torus lemmas (any field `k`)

- `coord_injective`: a tangent vector of a split torus is determined by its coordinates
  (from `Ngo.toralTangent`, which identifies tangent vectors with algebra maps out of the
  symmetric algebra of the character lattice).
- `conj_coord`: if `Ad(g)` carries the toral vector of `ξ` to that of `ζ` over a local ring,
  then some Weyl element `w` satisfies `coord ξ χ = coord ζ (w • χ)`. The proof takes the
  Bruhat-cell intertwining element `n` of the normalizer (`Ngo.Chevalley.cell_intertwining`),
  identifies its action on characters with a Weyl element (`normalizer_weyl`, from the Weyl group
  statement for the split pinning), and compares the two toral vectors through
  `Ngo.Chevalley.normalizer_action`. No regularity is needed.
- `weyl_coord`: conversely each Weyl element is realized by a conjugation acting on toral
  vectors by the corresponding permutation of coordinates (`Ngo.Chevalley.weyl_action`).

## Classes and Weyl orbits

- `mem_iff` unfolds membership in `stableToralClass d X`.
- `mem_iff_conjugate` (third part, first clause): if `Y₀` lies in the class, the tangent vector
  realizing `X` is unique by `coord_injective`, so another rational `Y` lies in the class exactly
  when `Y_K` is `G(K)`-conjugate to `Y₀_K`.
- `orbit_eq_of_mem` and `mem_of_orbit_eq` (third part, second clause): if `Y` lies in the
  classes of `X` and `X'`, the two toral vectors are conjugate, so `conj_coord` gives a Weyl
  element relating `X` and `X'`, and `toralOrbit_eq_iff` with `leviWeyl_univ` identifies this
  with equality of the full Weyl orbits; conversely `weyl_coord` moves a member of the class of
  `X` into the class of any Weyl translate.
- `conj_of_orbit_eq`: toral vectors whose coordinates lie in one Weyl orbit are
  `G(K)`-conjugate.

## Galois twist

- `galoisTwist d σ t` transports `t` along the coefficient action of `σ` through the base-change
  identification of `Lie(T)`; `galoisTwist_vector` says `σ(E(t)) = E(galoisTwist d σ t)`.
- `coord_galoisTwist`: the coordinates of the twist at the Galois-transformed character are the
  `σ`-conjugates of the coordinates of `t` (`Lie.characterValue_galoisRepresentation` together
  with the dual-number extension `galoisDualMap σ` of `σ`). Hence (`coord_galoisTwist_point`)
  the coordinates of the twist are the point `changePoint (d.galoisAction σ) σ X`.
- `mem_galois`: a rational member of the class of `X` lies in the class of that Galois
  conjugate point.
- `orbit_star`: the star action and the Galois action of `σ` on toral points give the same Weyl
  orbit, because they differ by a Weyl element
  (`GaloisPinningData.exists_weyl_mul_galoisAction_eq_starAction`).

## The three parts

1. `fixed_of_mem`: if `Y` lies in the class of `X`, then for every `X'` in the Weyl orbit of `X`,
   `Y` lies in the class of `X'` and of its Galois conjugate, so these have the same orbit; by
   `orbit_star` the star-twisted orbit of `X'` is the orbit of `X`. This is
   `IsFixedToralClass d X`.
2. Existence for quasi-split `G`: `exists_coord` gives `t` with coordinates `X` (an algebra map
   out of the symmetric algebra is determined by a linear map on the character lattice). If the
   class is fixed, `galois_conj_of_fixed` shows that `σ(E(t)) = E(galoisTwist d σ t)` is
   conjugate to `E(t)` for every `σ`, since the coordinates of the twist lie in the Galois orbit
   of `X`, which by `orbit_star` and the fixedness hypothesis is the orbit of `X`
   (`conj_of_orbit_eq`). Regularity of `X` is regularity of `t`. The statement
   `QuasiSplitRegularLieOrbitRationalStatement` then gives a rational `Y` and `g` with
   `Ad(g)(Y_K) = E(t)`, so `Y` lies in the class.
3. Uniqueness: `mem_iff_conjugate`, `orbit_eq_of_mem` and `mem_of_orbit_eq` as above.
