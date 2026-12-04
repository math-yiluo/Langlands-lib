# The ordinary factor of the corrected unitary coordinate

`corrected_factor_mem` treats a parameter `p = (u, v)` whose coordinate point lies in
the depth-`r` root block `U_{a,x,r} U_{2a,x,r}` of a multipliable root `a`. Let `p₀`
be the central parameter with second coordinate `v - λ u σ(u)`, where `λ` is the
trace-one element of maximal valuation and `σ` is the conjugation. Then the coordinate
point of `p p₀⁻¹` lies in `U_{a,x,r}`.

The proof uses the block model of the chart, whose indices are the normalized lattice
depths rather than the building depths. Write `ρ = Q.coords.latticeDepth x r`,
`τ = 2 * Q.coords.latticeDepth x (r / 2)` and `μ = ω(λ)`. The lattice depth
`latticeDepth x t = c (t - a(x - o)) - μ / 2` depends on the apartment point `x` through
the shift `a(x - o)` and on the normalization scale `c` of the valuation
(Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §C.1 and §C.5.4). The
integral points of the block model map onto the depth-`r` block, so `p` lies in the
unitary filtration product at `(ρ, τ)`, the subgroup
`X(K)_ρ · Z(K)_τ` (`IsRamifiedQuadraticValuation.mem_filtrationProduct_iff`). Thus
`p = q z` with `ω(q.second) ≥ 2ρ + μ`, and with `z` central (`z.first = 0`) and
`ω(z.second) ≥ τ + μ`. The central factor leaves the first coordinate unchanged, so `u` is
the first coordinate of `q`, and `le_omega_of_le_omega_second` gives `ω(u) ≥ ρ`.

Since `p₀` is central, its second coordinate is anti-invariant under the conjugation,
and the second coordinate of `p p₀⁻¹` is `λ u σ(u)`. By `le_omega_traceOneMax_mul` it
has valuation at least `2ρ + μ`. By `le_val_map_inclusion_iff`, this is exactly the
condition for the coordinate point to lie in the ordinary root filtration at building
depth `r`. Hence the point lies in `U_{a,x,r}`.

The correction and the valuation estimate follow Kaletha–Prasad, (C.4.1) and
Lemma C.4.2.
