# Proof of the uniqueness of normalized values

The module proves
`normalizedValueUnique : NormalizedValueUniqueStatement.{u, v, w}`, the statement of
`Langlands.Endoscopy.GenericIntertwining.NormalizedValueUniqueStatement`: if `R` is a
value at `s₀` of the normalized family `r_s⁻¹ J_s` on `S`
(`SameLeviFamily.IsNormalizedValue K S π J r s₀ R`), `G = Q.P K` for every `Q` in `S`, and
every `Q` in `S` has flat extensions for `K`, then
`SameLeviFamily.normalizedValue K S π J r s₀` agrees with `R` on `S × S`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 82–83: the normalized operator
at `λ = 0` is the value of the meromorphic family (2.3.8). That this value is determined
by the family is the uniqueness of analytic continuation; the proof below is that
argument in the compact picture of the Library's model of induction.

## Auxiliary results

- `mem_closure_inter_of_subset_closure`: if `U₁, U₂` are neighbourhoods of `x` with
  `U_i ⊆ closure O_i` and `O₁` is open, then `x ∈ closure (O₁ ∩ O₂)`. For a neighbourhood
  `t` of `x`, take an open `W ∋ x` inside `t ∩ U₁ ∩ U₂`; it meets `O₁` because
  `x ∈ closure O₁`, and the open set `W ∩ O₁` meets `O₂` because its points lie in
  `U₂ ⊆ closure O₂`.
- `LeviParabolic.sections_ext_of_eval_eq`: if every `g : G` is `p * k` with `p ∈ Q.P`
  and `k ∈ K`, two sections of `I_Q(ρ)` with the same values on `K` are equal. A section
  `v` satisfies `v(p k) = σ(p) v(k)` (the defining property of the coinduced functions,
  `Representation.coindV`), so its value at `p k` is determined by its value at `k`.
- `Parabolic.eval_sum_smul`: the value at `g` of a finite combination `∑ a_i • h_i` of
  sections is `∑ a_i • h_i(g)` (coercions of sums and scalar multiples in submodules).

## Proof of `SameLeviFamily.IsNormalizedValue.eq_of_isNormalizedValue`

Let `R₁, R₂` be two values at `s₀`, with holomorphic families `R'₁, R'₂`, neighbourhoods
`U₁, U₂` of `s₀` and open sets `O₁ ⊆ U₁`, `O₂ ⊆ U₂` with `U_i ⊆ closure O_i` and
`R'_i(s) = r_s⁻¹ J_s` on `S × S` for `s ∈ O_i`. Fix `Q, Q'` in `S`. By
`mem_closure_inter_of_subset_closure`, `s₀ ∈ closure (O₁ ∩ O₂)`.

The two intertwining maps `R₁ Q Q'` and `R₂ Q Q'` are compared on a section `f` of
`I_Q(π_{s₀})` (`Representation.IntertwiningMap.ext`, `LinearMap.ext`).

1. `HasFlatExtensions` gives a flat family `F` with `F s₀ = f`.
2. `HolomorphicAt` for `R'_i` and `F` gives `n_i`, coefficients `a_i` analytic at `s₀` and
   flat families `b_i` of sections of `I_{Q'}(π_s)` with
   `R'_i(s) Q Q' (F s) = ∑_j a_{ij}(s) • b_{ij}(s)` for `s` near `s₀`.
3. By `LeviParabolic.sections_ext_of_eval_eq` it suffices to compare the values at
   `k ∈ K`, and by `Module.forall_dual_apply_eq_zero_iff` (linear forms separate the
   vectors of the complex vector space `V`) to compare `ℓ` of these values for every linear
   form `ℓ` on `V`.
4. `hψ`: for any flat families `b_j`,
   `ℓ ((∑_j a_j(s) • b_j(s))(k)) = ∑_j a_j(s) ℓ(b_j(s₀)(k))`, by `Parabolic.eval_sum_smul`,
   linearity of `ℓ` and flatness (`b_j(s)(k) = b_j(s₀)(k)` for `k ∈ K`).
5. The functions `ψ_i(s) = ∑_j a_{ij}(s) ℓ(b_{ij}(s₀)(k))` are analytic at `s₀`
   (`Finset.analyticAt_fun_sum`), hence continuous there.
6. `hfreq`: `ψ₁ = ψ₂` frequently near `s₀`. Points of `O₁ ∩ O₂` occur frequently near `s₀`
   (`mem_closure_iff_frequently`), and near `s₀` both expansions of step 2 hold; at such
   a point `R'₁(s) Q Q' = r_s⁻¹ J_s Q Q' = R'₂(s) Q Q'`, and step 4 turns the two
   expansions into `ψ₁(s)` and `ψ₂(s)`.
7. `tendsto_nhds_unique_of_frequently_eq` gives `ψ₁(s₀) = ψ₂(s₀)`. Since
   `R_i Q Q' f = R'_i(s₀) Q Q' (F s₀)`, and the expansions hold at `s₀` itself
   (`Filter.Eventually.self_of_nhds`), step 4 at `s = s₀` identifies `ψ_i(s₀)` with
   `ℓ ((R_i Q Q' f)(k))`, which closes the goal.

## Proof of `normalizedValueUnique`

Unfolding `SameLeviFamily.normalizedValue`, the case where some value exists applies (it
is witnessed by `R`). For `Q, Q'` in `S`, `SameLeviFamily.extendByZero` returns the chosen
value at `(Q, Q')`, and `eq_of_isNormalizedValue` applied to the chosen value and `R`
gives the equality. The other case contradicts the existence of `R`.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
