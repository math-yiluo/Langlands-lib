# Coinvariant eigenvalues through a homomorphism with a complementary subgroup

Setting: `k` is a field, `G` and `L` are groups, `ρ` is a representation of `G` on `V`
and `σ` a representation of `L` on `W` over `k`. A homomorphism `ι : L →* G` and a
subgroup `M ≤ G` satisfy `G = M · ι(L)` (hypothesis `hfactor`: every `g` is
`m * ι l`). Coinvariants are the Library's `Jacquet.Localization.relations` with the
trivial character: `relations ρ U 1` is spanned by the vectors `ρ(u) v - v` with `u ∈ U`.

## Declarations

- `span_translate_range_hom_eq_top`: if `ρ` is irreducible and
  `f : σ → ρ ∘ ι` is a nonzero intertwiner, the vectors `ρ(m) f(w)` with `m ∈ M` and
  `w ∈ W` span `V`. The orbit of a nonzero `f(w)` spans `V`
  (`span_orbit_eq_top`), and `ρ(m ι l) f(w) = ρ(m) f(σ(l) w)`.
- `relations_le_comap_of_hom`: if `ι(U₂) ≤ U` for subgroups `U₂ ≤ L` and `U ≤ G`, an
  intertwiner `f : σ → ρ ∘ ι` maps `relations σ U₂ 1` into `relations ρ U 1`.
- `sub_smul_mem_relations_of_hom`: assume moreover that `ρ` is irreducible, `M`
  normalizes `U`, `ι(U₂) ≤ U`, `ι(z)` commutes with every element of `M`, `f` is
  nonzero, and `σ(z) w - c w ∈ relations σ U₂ 1` for every `w`. Then
  `ρ(ι z) v - c v ∈ relations ρ U 1` for every `v ∈ V`: the vectors `v` with this
  property form a subspace, which contains each `ρ(m) f(w)` because `ρ(ι z)` commutes
  with `ρ(m)`, `f` intertwines, and the relations are `M`-stable; by the first item this
  subspace is all of `V`.

## Origin

This is the usual Clifford-type argument that an operator commuting with `M` and acting
by a scalar on a generating subspace acts by that scalar everywhere, applied on the
level of coinvariants. It is used for covers of Levi subgroups of `GL_n`, where `M` is a
smaller covered Levi and `ι` includes the cover of one block.
