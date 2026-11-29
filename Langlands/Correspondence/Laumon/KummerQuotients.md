# Connected quotients of the Kummer covers of the punctured line

Module `Langlands.Correspondence.Laumon.KummerQuotients`, namespace `Langlands.Henniart.Laumon`.

Let `κ` be an algebraically closed field, `𝔾_m = gmOpen κ` the punctured line over `κ`, and
`gmKummerCover κ n hn` the Kummer cover `u ^ n = x` for `n ≥ 1` with `ringChar κ ∤ n`
(`Langlands.Correspondence.Laumon.TameCovers`). The fibre functor used throughout is
weil-conjectures's geometric fibre `Scheme.FiniteEtale.fiber (gmOnePoint κ)` at the point
`x = 1` (`gmOnePoint`, module `Langlands.Correspondence.Laumon.GmKummerModel`).

## Results

- `exists_simplyTransitive_gmKummerCover κ n hn`: there are endomorphisms
  `v : ZMod n → (gmKummerCover κ n hn ⟶ gmKummerCover κ n hn)` with `v 0 = 𝟙`,
  `v (a + b) = v a ≫ v b`, acting simply transitively on the fibre at `x = 1`. They are the
  automorphisms `u ↦ ζ ^ m u` of the Kummer cover. Here `ζ` is a primitive `n`-th root of unity
  of `κ` (Mathlib's `HasEnoughRootsOfUnity.exists_isPrimitiveRoot`, as `n` is invertible in `κ`),
  viewed as a constant function on `𝔾_m` through `gmConstantHom`. Its value at the point
  `x = 1` is again a primitive `n`-th root of unity, since a field homomorphism is injective. So
  weil-conjectures's `Scheme.EtaleTorsor.kummer` makes the cover a `ℤ / n`-torsor, and
  `EtaleTorsor.existsUnique_fiber_map_vaddHom` gives the simple transitivity. The total space of
  that torsor, as a finite étale cover, is `gmKummerCover κ n hn` by definition.
- `card_fiber_gmKummerCover κ n hn`: the fibre at `x = 1` has `n` points. The orbit map of a
  point is a bijection from `ZMod n` onto the fibre; the cover is connected
  (`isConnected_gmKummerCover`), so its fibre is nonempty.
- `exists_dvd_iso_gmKummerCover_of_hom κ N hN E hE f`: let `E` be a connected finite étale cover
  of `𝔾_m` and `f : gmKummerCover κ N hN ⟶ E` a morphism. Then there is a divisor `d` of `N`
  (so `d ≥ 1` and `ringChar κ ∤ d`) with `gmKummerCover κ d hd ≅ E`.

## Proof of `exists_dvd_iso_gmKummerCover_of_hom`

Take `d` to be the number of points of the fibre of `E`. By `index_cyclicCoverKernel`
(`Langlands.CategoryTheory.Galois.CyclicCoverQuotients`), `d` is the index of a subgroup of
`ZMod N`, so `d ∣ N` (`AddSubgroup.index_dvd_card`). Hence `d ≠ 0` and `ringChar κ ∤ d`. Write
`N = d * a`. The power map gives a morphism `gmKummerCoverHom : gmKummerCover κ N hN ⟶
gmKummerCover κ d hd`, `w = u ^ a`. The cover `gmKummerCover κ d hd` is connected and its fibre
has `d` points (`card_fiber_gmKummerCover`). So `E` and `gmKummerCover κ d hd` are connected
quotients of the connected object `gmKummerCover κ N hN` with fibres of the same size. The cyclic
group `ZMod N` acts simply transitively on the fibre of the source `gmKummerCover κ N hN`
(`exists_simplyTransitive_gmKummerCover`); in particular it acts transitively there, which is
the hypothesis of the general `Langlands.CategoryTheory.Galois.nonempty_iso_of_card_fiber_eq`.
That lemma then gives the isomorphism.

## Origin

The Kummer covers `u ^ n = x` are the covers of Laumon (1987), Remarque (1.1.3.7), p. 140, and
the power-map covers of Katz (1986), (1.1.1), p. 71. The covers dominated by `u ^ N = x` are
exactly the `u ^ d = x` with `d ∣ N`: this is the Galois correspondence for the cyclic Galois
cover `u ^ N = x` of `𝔾_m ⊗ κ`, with group `μ_N(κ) ≅ ℤ / N`. Together with the classification of
the connected covers tame at both ends, it gives the identification of the tame geometric
fundamental group of `𝔾_m` with `lim μ_N` that Laumon uses in the proof of Lemme (2.2.2.1),
p. 157 (see the page of `Langlands.Correspondence.Laumon.TameCovers`). In
`GeometricTameKummerCofinalityStatement` it is the step from a connected cover dominated by a
Kummer cover to a Kummer cover.
