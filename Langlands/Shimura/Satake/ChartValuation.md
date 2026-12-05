# The Iwasawa valuation of an unramified chart

Module `Langlands.Shimura.Satake.ChartValuation`, namespace
`Langlands.Shimura.KottwitzUnramified.Satake`.

## Setting

`c : UnramifiedChart σ p n` is an unramified chart with `0 < n` at a place `p` of `ℚ`
unramified in `K` (`hp : IsUnramifiedAt p K`). `Λ = localCocharacters E K p n` is the lattice of
rational cocharacters of the chart torus `T`. `λ ↦ λ(p)` is the Library's homomorphism
`c.cocharHom`, whose values are the points `c.cocharPoint λ` with matrix coordinates
`diag(p^{λ_w(k)})` and multiplier `p^{λ_c}`.

## Declarations

- `torus_mul_comm`: the chart torus is commutative. Its points are diagonal at every place.
- `cocharPoint_mem_level_eq_zero`: `λ(p)` lies in the level only for `λ = 0`. Integrality of
  `p^{λ_w(k)}` and of its inverse forces `λ_w(k) = 0`. Since there is a place above `p` and
  `n > 0`, the relation `λ_w(k) + λ_{w̄}(rev k) = λ_c` then forces `λ_c = 0`.
- `cochar_eq_of_mul_eq`: uniqueness in the Library's decomposition
  `T(ℚ_p) = λ(p) · (T ∩ K_p)` (`UnramifiedChart.exists_cocharHom_mul_level`).
- `torusValAux t` is the cocharacter of that decomposition (`torusValAux_spec`, `torusValAux_eq`,
  `torusValAux_mul`, `torusValAux_one`). `torusVal : T →* Multiplicative Λ` is the resulting
  homomorphism. It satisfies `torusVal_cocharHom` (`λ(p) ↦ λ`) and `torusVal_of_mem_level` (it is
  trivial on `T ∩ K_p`).
- `torusProjection_mem_level`: the diagonal part of a point of `B ∩ K_p` lies in the level.
- `borelVal = torusVal ∘ torusProjection`, a homomorphism on the Borel subgroup that is trivial
  on `B ∩ K_p` (`borelVal_of_mem_level`). `borelVal_indep`: if `g k₁` and `g k₂` lie in `B` with
  `k₁, k₂ ∈ K_p`, they have the same value.
- `chartVal g` is the value of `borelVal` at `g k ∈ B` for the `k ∈ K_p` given by the Iwasawa
  decomposition `exists_mul_mem_borel`. By `chartVal_eq` the choice of `k` does not matter, and
  `chartVal_of_mem_borel` gives its value on `B`.
- `chartValuation : IwasawaValuation c.level c.borel Λ` is `chartVal` as an Iwasawa valuation in
  the sense of `Langlands.Shimura.Satake.IwasawaSatake`. It is right `K_p`-invariant and
  satisfies `ν(b g) = ν(b) + ν(g)` for `b ∈ B`, and every point is `b k`.
  `chartValuation_cocharPoint`: `ν(λ(p)) = λ`.

## Source

On the torus, `torusVal` is the map `ord_M : M → Λ` through which Cartier
defines the Satake transform. See *Representations of p-adic groups: a survey*, Corvallis I
(1979), §4.2 (printed pp. 146–148), source `cartier-1979-representations-padic-groups`, here with
`M = T`. `chartValuation` extends it to `G` through the Iwasawa decomposition `G = P K`.
