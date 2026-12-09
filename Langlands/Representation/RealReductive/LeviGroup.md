# The real reductive groups `Z_G(A)` and `M`

Module `Langlands.Representation.RealReductive.LeviGroup`, namespace `Langlands.RealReductive`.
It fixes a linear real reductive group `R : RealReductiveGroup 𝔸 G` (module
`Langlands.Representation.RealReductive.Basic`) and a parabolic pair `P : ParabolicPair R` with
split part `𝔞 = P.splitPart` (module `Langlands.Representation.RealReductive.Parabolic`). It
gives the centralizer `Z_G(A) = P.leviSubgroup` and the group `M = ⁰Z_G(A) =
P.zeroLeviSubgroup` of `Parabolic` the structure of linear real reductive groups. No
hypothesis is placed on `R`: it need not be of inner type, and `G` need not be connected.

The fields come from parts (i) and (ii) of `CentralizerRealReductiveStatement` (module
`Langlands.Representation.RealReductive.CentralizerRealReductiveStatement`), which the theorem
`centralizerRealReductive` of the module
`Langlands.Representation.RealReductive.CentralizerRealReductiveProof` proves. The hulls and
their equations are the ones defined in the statement's module.

## `ParabolicPair.leviGroup : RealReductiveGroup 𝔸 P.leviSubgroup`

- `dagger` and `dagger_isPositive` are the involution `R.dagger` of `R` and its positivity.
- `toUnits` is `R.toUnits.comp P.leviSubgroup.subtype`, the restriction of the realization of
  `G`. Its `isEmbedding` composes the inclusion of the subgroup with `R.isEmbedding`.
- `equations` is `P.leviHullEquations`: the equations `R.equations` of the hull of `R` together
  with the commutation equations `u ↦ ℓ (u X − X u)` for `X ∈ 𝔞` and real linear forms `ℓ` on
  `𝔸`. `hull` is `Z_H(A) = P.leviHull`, the units of the hull `H = R.hull` of `R` that commute
  with every element of `𝔞`.
- Part (i) of the statement supplies the rest: the equations are polynomial functions
  (`equations_le`), their common zeros in `𝔸ˣ` are exactly `Z_H(A)` (`mem_hull`), and `Z_H(A)`
  is `†`-stable (`dagger_mem_hull`). An element `g ∈ G` lies in `Z_G(A)` exactly when
  `R.toUnits g ∈ Z_H(A)`, which gives `range_le`. For `isOpen_range`: the range of the
  restricted homomorphism is the image `R.toUnits '' Z_G(A)`, and its `subgroupOf` in the hull
  has as carrier the inverse image of that image under the inclusion `Z_H(A) → 𝔸ˣ`. Part (i)
  says this set is open. Part (i) also gives `dagger_mem_range`: for `g ∈ Z_G(A)` there is
  `g' ∈ Z_G(A)` with `R.toUnits g' = (R.toUnits g)†`.

The lemmas `leviGroup_toUnits_apply`, `leviGroup_dagger`, `leviGroup_hull` and
`leviGroup_equations` state these fields (each holds by `rfl`).

## `ParabolicPair.zeroLevi : RealReductiveGroup 𝔸 P.zeroLeviSubgroup`

- `dagger`, `dagger_isPositive`, `toUnits` and `isEmbedding` are as for `leviGroup`, with
  `P.zeroLeviSubgroup` in place of `P.leviSubgroup`.
- The hull depends on a basis of `𝔞`. Part (ii) of the statement says that `𝔞` has an
  integral weight basis `b`, indexed by `Fin d` (`P.IsIntegralWeightBasis b`: left
  multiplication on `𝔸` by every basis vector is diagonalizable with integer eigenvalues).
  The definition chooses one such basis with `Classical.choose`.
- `equations` is `P.zeroLeviHullEquations b`, and `hull` is the subgroup of `𝔸ˣ` with carrier
  the character-square hull `H_M = P.zeroLeviHull b`. `H_M` consists of the units `u` of the
  hull of `R` that commute with every `X_i = b i` and satisfy `χ_{X_i}(u)² = 1`, where
  `χ_X(u) = ∏_n det (L_u |_{E_n(X)})^n` and `E_n(X)` is the `n`-eigenspace of left
  multiplication by `X`.
- Part (ii) for the chosen basis supplies `1 ∈ H_M` and closure under products and inverses
  (so the carrier is a subgroup), `equations_le`, `mem_hull` and `dagger_mem_hull`. An element
  `g ∈ G` lies in `M` exactly when `R.toUnits g ∈ H_M`, which gives `range_le`. The proofs of
  `isOpen_range` and `dagger_mem_range` are the same as for `leviGroup`, with `M` and `H_M`.

The lemmas `zeroLevi_toUnits_apply` and `zeroLevi_dagger` state the realization and the
involution. `exists_zeroLevi_hull` states that the hull and the equations of `P.zeroLevi` are
`P.zeroLeviHull b` and `P.zeroLeviHullEquations b` for some integral weight basis `b` of `𝔞`.
Only the hull and its equations depend on the chosen basis. The group `P.zeroLeviSubgroup`,
its topology, its realization in `𝔸ˣ` and its involution do not.

## Maximal compact subgroups

`leviGroup_maximalCompact` and `zeroLevi_maximalCompact` identify the maximal compact subgroups
`P.leviGroup.maximalCompact` and `P.zeroLevi.maximalCompact` with
`R.maximalCompact.subgroupOf P.leviSubgroup` and `R.maximalCompact.subgroupOf
P.zeroLeviSubgroup`, that is with `K ∩ Z_G(A)` and `K ∩ M` for `K = R.maximalCompact`. The
proof uses the criterion `g ∈ K ↔ (R.toUnits g)† · R.toUnits g = 1`
(`RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self`), which reads the same in `G` and in
the subgroups because the realization and the involution are restrictions.

## Example

Let `J = [[0,1],[1,0]]` and let `G ⊆ GL₂(ℝ)` be the real points of the orthogonal group of the
form `J`, with `† = transpose` (the group of §1.7 of the design note
`notes/representation/real-reductive-groups-design.md`): `G` consists of the matrices
`d(t) = diag(t, t⁻¹)` and `J d(t)`, `t ∈ ℝˣ`. Take the hull `H = G`, cut out by the equations
`gᵀ J g = J`. The Lie algebra of `G` is `𝔞 = ℝ·X` with `X = diag(1, −1)`, and `𝔞` is the
split part of a parabolic pair with `N = 1`. Then `Z_G(A) = {d(t) : t ∈ ℝˣ}`, since `J d(s)`
conjugates `X` to `−X`, and its hull `Z_H(A)` is the same diagonal group. Left
multiplication by `X` on `𝔸 = M₂(ℝ)` multiplies the first row by `1` and the second row by `−1`,
so `X` is an integral weight basis, with `E_1(X)` the matrices with zero second row and
`E_{−1}(X)` the matrices with zero first row. For `u = d(t)` the determinants of `L_u` on these
two planes are `t²` and `t⁻²`, so `χ_X(u) = t² · (t⁻²)⁻¹ = t⁴`. The condition `χ_X(u)² = 1`
leaves `t = ±1`, so `H_M = {d(1), d(−1)}`, which is `M` itself. In `Z_H(A) ≅ ℝˣ` the finite
group `M` has empty interior, so `Z_H(A)` could not serve as the hull of `M`: this is why
`zeroLevi` uses the character-square hull.

## Sources

- N. R. Wallach, *Real Reductive Groups I* (1988), 2.2.4, printed p. 49 (PDF p. 69): the
  group of `g ∈ G` with `Ad(g)` the identity on `𝔞` is a real reductive group, because this
  is an algebraic condition that is invariant under taking adjoints; 2.2.6, printed p. 50
  (PDF p. 70): the centralizer `M_F` of `𝔞_F` (here `Z_G(A)`) is a real reductive group with
  split component `A_F`; 2.2.7, printed p. 51 (PDF p. 71): `P_F = M_F N_F` and the Langlands
  decomposition `⁰M_F × A_F × N_F → P_F` (here `M = ⁰Z_G(A)`).
  `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
- The [Library design](../../../notes/representation/real-reductive-groups-design.md) (§4, WP6,
  D6.1′ and S5.1) specifies these constructors, with the hulls and fields of S5.1.
