# The change of χ-data: cochains of LS (2.5), cocycles of `Δ_III₂`, terms of `Δ_II`

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §2.5 (the cochain `r_p` and the χ-data embeddings), (2.6.3), §3.3, Lemma 3.3.D (p. 25),
and §3.5, Lemma 3.5.A (p. 27).

The module `Langlands.Endoscopy.TransferFactor.ChiDataCochain` proves the parts of the change of
χ-data that do not involve the groups `G`, `H` or the correspondence for tori. It uses the
definitions of `Langlands.Endoscopy.TransferFactor.ChiEmbedding` (through
`Langlands.Endoscopy.TransferFactor.DeltaIIITwo`): `tensorPoint`, `dualAct`, `cosetRep`,
`cosetCocycle`, `plusStabilizer`, `pmStabilizer`, `chiSection`, `orbitCochain`, `chiCochain`,
`IsChiChoice`, `IsWeilChiDatum`, `IsChiEmbedding`, `IsDualCocycle`, and those of
`Langlands.Endoscopy.TransferFactor.Toral`: `deltaII`, `chiValue`, `rootArgument`, `rootValue`,
`IsADatum`, `IsChiDatum`. The sections of the module are as follows.

## `TensorPoint`

`tensorPoint pair z α`, the point `z ⊗ α` of `T̂ = Hom(Y, ℂˣ)`, is multiplicative in `z`
(`tensorPoint_mul`), sends `z⁻¹` to `z ⊗ (-α)` (`tensorPoint_inv`) and `1` to `1`. For a Galois
invariant pairing, the action `dualAct` of `w` sends `z ⊗ α` to `z ⊗ σ_w α`
(`dualAct_tensorPoint`); `ChiDataCochain.dualAct_mul` and `dualAct_prod` say the action is multiplicative.

## `Transversal`

For a right transversal `S` of a subgroup `H` of `W`, `cosetRep H S a` is the element of `S` in
the coset `H a` (`cosetRep_spec`, `cosetRep_eq`), and `cosetCocycle H S t w` lies in `H`.
`cosetCocycle_mul` is LS's rule `u_i(w w') = u_i(w) u_{i'}(w')` of §2.5, where
`w_i w = u_i(w) w_{i'}`; it comes from `cosetRep_mul`: `rep(t w w') = rep(rep(t w) w')`.
`prod_cosetRep_mul`: right multiplication by `w` permutes a finite right transversal, so
`∏_{t ∈ S} f(rep(t w)) = ∏_{t ∈ S} f(t)` (by `Finset.prod_nbij'`, with inverse
`t ↦ rep(t w⁻¹)`).

## `Section`

Lemmas on `W_{+α} ≤ W_{±α}` (the elements with `σ_w α = α`, respectively `σ_w α = ±α`): an
element of `W_{±α} \ W_{+α}` sends `α` to `-α`, conjugates `W_{+α}` into itself
(`conj_mem_plus`), and the product of two such elements lies in `W_{+α}`. For a transversal
`{v₀, v₁}` of `W_{+α}` in `W_{±α}` with `v₀ ∈ W_{+α}`, `cosetRep_plus_of_mem` and
`cosetRep_plus_of_not_mem` compute `rep(v₀ u)`.

`IsChiQuotientAt q ρ ζ α` collects the conditions on `ζ_α : W → ℂˣ` used below:

* `map_mul`: `ζ_α` is multiplicative on `W_{+α}`;
* `conj`: conjugation by `g ∈ W_{±α} \ W_{+α}` inverts `ζ_α` on `W_{+α}`;
* `sq`: `ζ_α(g²) = 1` when `σ_g α = -α`.

These are the properties of LS §2.5 (i)–(iii) that are inherited by quotients of characters.
`IsChiQuotientAt.map_one` and `IsChiQuotientAt.conj_plus` (conjugation by `W_{+α}` fixes
`ζ_α`) follow. `chiSection_of_mem`: the section `s(u) = ζ_α(v₀(u))` of LS (2.5) built from `ζ`
equals `ζ_α(u)` on `W_{+α}`. `chiSection_mul`: on `W_{±α}` it is a crossed homomorphism for the
sign action through `W_{±α}/W_{+α}`,

`s(u u') = s(u) · s(u')^{±1}`, with the sign `+` if and only if `u ∈ W_{+α}`.

The proof treats the four cases `u, u' ∈ W_{+α}` or not. In the case `u, u' ∉ W_{+α}` it writes
`v₀ u u' v₀⁻¹` as `(v₀ u v₁⁻¹) · g (v₀ u' v₁⁻¹) g⁻¹ · g²` with `g = v₁ v₀⁻¹`, and uses all three
conditions.

## `Cocycle`

`orbitCochain_isDualCocycle` (LS (2.5), (2.6.3)): the orbit cochain
`w ↦ ∏_{t ∈ S} s(u_t(w)) ⊗ σ_t⁻¹ α` built from `ζ` is a 1-cocycle of `W` in `T̂` (`IsDualCocycle`)
when `ζ_α` satisfies `IsChiQuotientAt`, `S` is a right transversal of `W_{±α}` in `W`, `{v₀, v₁}`
is one of `W_{+α}` in `W_{±α}` with `v₀ ∈ W_{+α}`, and the pairing is Galois invariant. The proof
splits each factor by `cosetCocycle_mul` and `chiSection_mul`; the sign of `chiSection_mul` is
absorbed by `tensorPoint_inv`, since `σ_u⁻¹ α = -α` for `u ∉ W_{+α}`. The second factors
reassemble to `w · c(w')` by `prod_cosetRep_mul`.

`orbitCochain_mul` and `chiCochain_mul` (LS (2.6.3)): replacing `χ` by `χ ζ` multiplies the
orbit cochain of `χ` by that of `ζ`, and the cochain `r_p` of LS (2.5) (`chiCochain`) by
`∏_{α ∈ Λ} orbitCochain ζ α (S α) (v₀ α) (v₁ α)`, for the same choices `Λ, S, v₀, v₁`. The sign
factor of `chiCochain` does not involve `χ`.

## `CocycleGroup`

1-cocycles in `T̂` form a group: `isDualCocycle_one`, `IsDualCocycle.mul`, `IsDualCocycle.inv`,
`isDualCocycle_prod` (`T̂` is commutative). For a pairing `pair` with `IsTorusPairing`,
`IsTorusPairing.map_one`, `IsTorusPairing.map_inv` and `IsTorusPairing.map_prod` follow from its
fields `coboundary` and `map_mul`; `map_inv` and `map_prod` are stated for 1-cocycles.

## `Embedding`

`IsChiEmbedding.chiChange` (LS (2.6.3)): let `c` be the matrix part of a χ-data embedding for the
Weil-side χ-data `χ` (`IsChiEmbedding`), and let `χ'` be other Weil-side χ-data for the same
roots. Then there are choices `Λ, S, v₀, v₁` (`IsChiChoice`) such that
`w ↦ j(z(w)) c(w)`, with `z = ∏_{α ∈ Λ} orbitCochain (χ'/χ) α (S α) (v₀ α) (v₁ α)`, is the matrix
part of a χ-data embedding for `χ'`, with the same `j`, `x` and `s₀`. The choices are those that
`IsChiEmbedding` provides for `c`, and the proof is `chiCochain_mul`.

## `DeltaIIITwoChange`

`IsDeltaIIITwoCocycle.chiChange` (LS (2.6.3) for `G` and `H`): if `a` is a cocycle of LS §3.5 for
the χ-data `χ` (`IsDeltaIIITwoCocycle`), and `χ'` are Weil-side χ-data for the roots of `G` and
of `H`, then `z_H · a · z_G⁻¹` is such a cocycle for `χ'`. Here `z_G` and `z_H` are the products
of the orbit cochains of `χ'/χ` for the choices of the two χ-data embeddings, given by
`IsChiEmbedding.chiChange`.

## `WeilQuotient`

`isChiQuotientAt_div`: for Weil-side χ-data `χ`, `χ'` and `α ∈ R`, the quotient `ζ = χ'/χ`
satisfies `IsChiQuotientAt` at `α`. Multiplicativity passes to the quotient. For `sq`, the field
`symmetric` of `IsWeilChiDatum` gives `χ_α(g²) = χ'_α(g²) = -1` when `σ_g α = -α`, so the quotient
is `1`. For `conj`, the Galois condition of `IsWeilChiDatum` at
`g ∈ W_{±α} \ W_{+α}` gives `ψ_{-α}(g v g⁻¹) = ψ_α(v)`, and the condition `ψ_{-α} = ψ_α⁻¹` turns
this into `ψ_α(g v g⁻¹) = ψ_α(v)⁻¹`, for `ψ = χ` and `ψ = χ'`.

## `DeltaII`

These lemmas are for the factor `deltaII` of `Langlands.Endoscopy.TransferFactor.Toral`, with
values `chiValue` extended by `0` at `0`.

* `chiValue_eq_mul_div` and `deltaII_eq_mul_div`: `Δ_II` for `χ'` is `Δ_II` for `χ` times
  `∏_O (χ'/χ)_α((α(γ) - 1)/a_α)` over the Galois orbits `O` of `R \ RH`, with `α = O.out`. This
  is the first step of the proof of LS Lemma 3.3.D.
* `rootValue_neg`: `(-α)(γ) = α(γ)⁻¹`. `rootArgument_neg`: for `a`-data (`a_{-α} = -a_α`),
  `(α(γ)⁻¹ - 1)/a_{-α} = ((α(γ) - 1)/a_α)/α(γ)`.
* `rootValue_eq_div_galois` (proof of LS Lemma 3.5.A): if `τα = -α` and
  `x = (α(γ) - 1)/a_α ≠ 0`, then `α(γ) = x/τ(x)`. It combines `rootArgument_galois` and
  `rootArgument_neg`.
* `rootArgument_mem` and `IsRationalPoint.rootValue_mem`: for a rational point `γ`, `(α(γ) - 1)/a_α` (when
  nonzero) and `α(γ)` lie in `F_α^×` (`rootFieldUnits`).
* `chiDatum_div_map_mul`: `(χ'/χ)_α` is a character of `F_α^×`. `chiDatum_div_eq_one`: for a
  symmetric `α`, `(χ'/χ)_α` is trivial on `F_{±α}^×`, since both `χ_α` and `χ'_α` restrict there
  to the quadratic character of `F_α/F_{±α}`.
* `chiValue_div_mul_neg` (LS Lemma 3.3.D for a pair of orbits `O ≠ -O`): when
  `(α(γ) - 1)/a_α ≠ 0`, the terms of `χ'/χ` at `α` and `-α` multiply to `(χ'/χ)_α(α(γ))`. With
  `u = (α(γ) - 1)/a_α` and `v = α(γ)`, the argument at `-α` is `u/v`, and
  `(χ'/χ)_{-α} = (χ'/χ)_α⁻¹` on `F_α^×`.

## `PMConj`

`IsPMConj q ρ β α` says that `β = σ_w α` or `β = -σ_w α` for some `w ∈ W`: `β` lies in the pair
of orbits `±O` of `α`. This is the relation in the field `orbit` of `IsChiChoice`. It is an
equivalence relation (`IsPMConj.refl`, `IsPMConj.symm`, `IsPMConj.trans`), and a set stable under
`W` and negation is stable under it (`IsPMConj.mem`). `IsChiChoice.exists_rep` and
`IsChiChoice.eq_of_isPMConj`: the choices `Λ` contain exactly one element of each pair of orbits.

`IsChiChoice.prod_filter_mem_eq`: let `Λ` be choices for `R` and `ΛH` choices for a subset
`RH ⊆ R` stable under `W` and negation. Then for a function `V` constant on the pairs of orbits,
`∏_{α ∈ Λ, α ∈ RH} V(α) = ∏_{β ∈ ΛH} V(β)`. The proof is `Finset.prod_nbij'` with the maps that
send an element to the representative in the other set of its pair of orbits.
