# Cartan subalgebras, Cartan subgroups, split rank and Weyl groups

Module `Langlands.Representation.RealReductive.Cartan`, namespace `Langlands.RealReductive`.
Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group (module
`Langlands.Representation.RealReductive.Basic`), with Lie algebra `𝔤 = R.lieAlgebra`, the
space `𝔭 = R.pSpace` of the `X` with `X† = X`, the differential `θ = R.lieCartan`,
`θ X = -X†`, of the Cartan involution (module `Langlands.Representation.RealReductive.LieAlgebra`),
the group `⁰G = R.zeroGroup` and the split component `𝔞_G = R.lieSplitComponent = 𝔭 ∩ 𝔷(𝔤)`
of the Lie algebra (module `Langlands.Representation.RealReductive.SplitComponent`), and the
adjoint representation `R.adjoint : G →* (𝔤 ≃ₗ[ℝ] 𝔤)`, `Ad(g)X = gXg⁻¹` (module
`Langlands.Representation.RealReductive.InnerType`). The module makes five definitions, for
every `R` and every Lie subalgebra `𝔥 : LieSubalgebra ℝ R.lieAlgebra`, with no inner-type or
connectedness hypothesis. They are the item D14.1 of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP14). The module
proves no structure theorem about them.

## Definitions

- `R.IsCartanSubalgebra 𝔥 : Prop` is Mathlib's `𝔥.IsCartanSubalgebra`: `𝔥` is nilpotent and
  equal to its own normalizer in `𝔤`.
- `R.cartanSubgroup 𝔥 : Subgroup R.zeroGroup` is
  `H = {g ∈ ⁰G : Ad(g)X = X for all X ∈ 𝔥}`, the centralizer of `𝔥` in `⁰G`.
  `R.mem_cartanSubgroup` unfolds membership. When `𝔥` is a Cartan subalgebra, `H` is its
  Cartan subgroup in `⁰G`.
- `R.IsThetaStableCartan 𝔥 : Prop` holds when `𝔥` is a Cartan subalgebra and `θ 𝔥 = 𝔥`
  (the image of `𝔥` under `R.lieCartan` is `𝔥`, as submodules of `𝔤`).
- `R.splitRank 𝔥 : ℕ` is `dim (𝔥 ∩ 𝔭) − dim 𝔞_G` (`Module.finrank ℝ`, subtraction in `ℕ`).
  For a θ-stable Cartan subalgebra, `𝔥 = 𝔱 ⊕ 𝔞` with `𝔱 = 𝔥 ∩ 𝔨` (`𝔨` the `X` with
  `X† = −X`) and `𝔞 = 𝔥 ∩ 𝔭`, and
  `R.splitRank 𝔥 = dim 𝔞 − dim 𝔞_G` is the split rank of `H`. A Cartan subalgebra contains
  the centre `𝔷(𝔤)`, which normalizes it (this is also used in Wallach 1988, proof of 2.3.3,
  printed p. 57), so `𝔞_G = 𝔭 ∩ 𝔷(𝔤) ⊆ 𝔞` and the subtraction in `ℕ` is the dimension of a
  complement of `𝔞_G` in `𝔞`. For a subalgebra
  that is not θ-stable the number has no role.
- `R.cartanWeylGroup 𝔥` is the group `W(⁰G, H) = N_{⁰G}(H)/H`: the quotient of the
  normalizer `Subgroup.normalizer H` of `H` in `⁰G` by `H`, viewed as a subgroup of that
  normalizer (`Subgroup.subgroupOf`). It is an `abbrev`, so its group structure is
  `QuotientGroup`'s, with the normality of `H` in its normalizer given by Mathlib's instance
  `Subgroup.normal_in_normalizer`.

The design note also writes `A_H = exp(𝔞 ∩ ⁰𝔤)`, `⁰𝔤` the Lie algebra of `⁰G`, and
`H = T A_H` with `T = H ∩ K`. These are notation for its statements; this module defines
neither `T` nor `A_H`.

## Sources

Wallach, *Real Reductive Groups I* (1988), 0.2.1, 2.1.1 and §2.3–2.4 (printed pp. 4, 42,
56–62):

- 0.2.1 (printed p. 4): for a complex reductive Lie algebra, a Cartan subalgebra is a
  subalgebra maximal among the abelian subalgebras `𝔥` with `ad X` semisimple for every
  `X ∈ 𝔥` (a maximal toral subalgebra). For complex reductive Lie algebras these are exactly
  the nilpotent, self-normalizing subalgebras, the convention of Mathlib's
  `LieSubalgebra.IsCartanSubalgebra`. Write `𝔤 = 𝔷 ⊕ 𝔰` with `𝔷` the centre and `𝔰`
  semisimple. A subalgebra of either kind contains `𝔷` (a self-normalizing subalgebra
  contains the centre, which normalizes it; a maximal toral subalgebra contains it by
  maximality, as `ad Z = 0` for `Z ∈ 𝔷`), so it is `𝔷 ⊕ (𝔥 ∩ 𝔰)`, and `𝔥 ∩ 𝔰` is a
  subalgebra of the same kind in `𝔰`. For semisimple `𝔰` over `ℂ` the Cartan subalgebras
  in the nilpotent, self-normalizing sense are the maximal toral subalgebras (Humphreys,
  *Introduction to Lie Algebras and Representation Theory* (1972), §15.3).
- 2.1.1 (printed p. 42): the Cartan involution of `𝔤` is `θ(X) = −X*`, which is
  `R.lieCartan`.
- 2.3.1 (printed p. 56): a Cartan subalgebra of `𝔤` is a subalgebra `𝔥` such that `𝔥_ℂ` is
  a Cartan subalgebra of `𝔤_ℂ` in the sense of 0.2.1. `R.IsCartanSubalgebra` uses
  Mathlib's definition on `𝔤` itself. By 0.2.1 and the comparison above, Wallach's
  condition says that `𝔥_ℂ` is nilpotent and self-normalizing in `𝔤_ℂ`, and this holds
  exactly when `𝔥` is nilpotent and self-normalizing in `𝔤`: the normalizer of `𝔥` is the
  kernel of the real linear map `X ↦ (Y ↦ [X, Y] mod 𝔥)` from `𝔤` to `Hom(𝔥, 𝔤/𝔥)`, and the
  normalizer of `𝔥_ℂ` in `𝔤_ℂ` is the kernel of its complexification, hence the
  complexification of the normalizer of `𝔥`; and `𝔥_ℂ` is nilpotent exactly when `𝔥` is,
  since the lower central series commutes with extension of scalars. The module does not
  prove this comparison.
- 2.3.3 (printed p. 57): every Cartan subalgebra of `𝔤` is `Int(𝔤)`-conjugate to a
  θ-invariant one; θ-stability is the condition `θ𝔥 = 𝔥` of `R.IsThetaStableCartan`.
- 2.3.6 (printed p. 59): a Cartan subgroup of `G` is `C_G(𝔥) = {g ∈ G : Ad(g)|_𝔥 = I}`
  for a Cartan subalgebra `𝔥`. `R.cartanSubgroup` takes the same centralizer inside `⁰G`,
  as the design note does, because the statements built on it (the Weyl integration
  formula and Harish-Chandra's invariant integral) are made on `⁰G`.
- 2.4.3 (printed p. 62): for representatives `𝔥_j` of the conjugacy classes of θ-stable
  Cartan subalgebras, `W_j = N_j/H_j` with `N_j = {g ∈ G : Ad(g)𝔥_j = 𝔥_j}`.
  `R.cartanWeylGroup` takes the normalizer `N_{⁰G}(H)` of the subgroup `H` in `⁰G` and
  quotients it by `H`, giving `N_{⁰G}(H)/H`, as in the design note. The module does not compare it with the normalizer of
  `𝔥`.

The split rank `dim 𝔞 − dim 𝔞_G` is the definition of the design note (D14.1): it subtracts
the split component `𝔞_G`, which every Cartan subalgebra contains, so that it is the
dimension of `𝔞 ∩ ⁰𝔤` when `𝔤 = ⁰𝔤 ⊕ 𝔞_G` (`⁰𝔤` the Lie algebra of `⁰G`).
