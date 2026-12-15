# The limit formula of Theorem II.2.2 from its finite expansions

`kpThetaWhittakerStatement` proves the limit formula of Kazhdan and Patterson
(*Metaplectic forms*, §II.2, pp. 118–120, with the factor of their *Corrections*, p. 419).
For each pure tensor, the normalized sums eventually equal the Whittaker coefficient
of the residue. The key is to construct a single function `C` from the coefficient
functions `c_S` for large finite sets of places using the identity
`c_S(η) T(S) = c_{S'}(η) T(S')` on the common domain.

## Auxiliary facts

- `kpWhittakerCorrection_ne_zero` proves `T(S) ≠ 0`. Every factor at a finite place is a geometric
  sum `1 + q⁻¹ + ⋯ + q^{-k}` of the nonnegative real number `q⁻¹`, so it is positive
  (`geom_sum_pos`). The factor at an infinite place is `1`.
- `exists_mem_kpPlaceSetCover` shows that every element of a restricted product `kpAdelicLocalProduct D H`
  lies in `G̃_𝔸(S)` for some finite `S`. A restricted family lies in the lifted level at all but
  finitely many places, and `S` is the set of the remaining places.

## The reduction

`kpThetaWhittakerProperties_of_expansion` proves `KPThetaWhittakerProperties` for every cover
`D` from `KPThetaWhittakerExpansionProperties` and `KPThetaWhittakerCompatibilityProperties`.
Let `S₀` be the union of the two finite sets these statements provide. Choose a coefficient
function `c_S` at every `S ⊇ S₀`.

1. For `S, S' ⊇ S₀` and `η ∈ G̃_𝔸(S) ∩ G̃_𝔸(S')`, `c_S(η) T(S) = c_{S'}(η) T(S')`. If
   `η ∈ H̃_𝔸`, compare both sides with the value at `S ∪ S'` by compatibility. We have `η ∈ G̃_𝔸(S ∪ S')`
   because `G̃_𝔸(S)` grows with `S` (`kpPlaceSetCover_mono`, from
   `Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets`). Otherwise both sides vanish,
   because coefficient functions vanish off `H̃_𝔸(S)`.
2. Put `C(η) = c_S(η) T(S)` for `S = S₀ ∪ S_η`, where `S_η` is a finite set with
   `η ∈ G̃_𝔸(S_η)`. Put `C(η) = 0` when no such set exists. By step 1, `C(η) = c_S(η) T(S)` for
   every `S ⊇ S₀` with `η ∈ G̃_𝔸(S)`.
3. The transformation law. Let `h ∈ H̃_{*,𝔸}` and `η ∈ H̃_𝔸`, and suppose that `η` lies in some
   `G̃_𝔸(S_η)`. Take `S = S₀ ∪ S_h ∪ S_η`, where `h ∈ G̃_𝔸(S_h)`. Then the law for `C` is the
   law for `c_S` multiplied by `T(S)`. Otherwise `h η` lies in no `G̃_𝔸(S)` either, and both
   values of `C` are `0`.
4. The limit. Let `f` be a pure tensor whose local factors are `1` on the lifted levels outside
   a finite set `S_F`. Since `f` has finite level, `exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel`
   gives a finite set `S_f` such that `f` is right invariant under `liftedLevelAway S_f`, the lift
   of the levels at the places outside `S_f`. For `S ⊇ S₀ ∪ S_F ∪ S_f`, `f` is therefore right
   invariant under `liftedLevelAway S`, so it is spherical outside `S`. Every representative of
   a coset lies in `H̃_𝔸(S)`, so step 2 gives
   `T(S)⁻¹ ∑ C(η) Λ_S(η, f) = ∑ c_S(η) Λ_S(η, f) = W(θ(f₀))`. Hence the expression is
   eventually constant along the finite sets of places, and it tends to `W(θ(f₀))`.

`kpThetaWhittakerStatement_of_expansion` specializes the reduction to the number field cover.
To conclude `KPThetaWhittakerStatement`, the theorem `kpThetaWhittakerStatement` applies it
to `kpThetaWhittakerExpansion` from `KPThetaWhittakerFiniteExpansionProof` and
`kpThetaWhittakerCompatibility` from `KPThetaWhittakerCompatibilityProof`.
