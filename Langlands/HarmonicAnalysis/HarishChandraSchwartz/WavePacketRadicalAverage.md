# Compact compression of the radical average

`integral_radicalTrace_mul_pow_eq` is the averaging step in the proof of
Waldspurger VI.4.1(2), for an arbitrary smooth complex representation
`π` of a topological group `G`. Let `U` be a closed subgroup that is a
locally compact Hausdorff nonarchimedean group, with a Haar measure `μ`,
and let `H` be a compact open subgroup with an Iwahori
contraction `IsIwahoriContraction H U M Ubar a` by an element `a`. For an
`H`-fixed vector `v`, an integer `n ≥ 0` and a linear functional `L`,

`∫_{u ∈ U, u ∈ H} L(π(u aⁿ) v) dμ(u) = μ(H ∩ U) · L(eₙ v)`,

where `eₙ` is the `n`th power of the compact compression
`compressedAction π hπ H hH a` on the `H`-fixed vectors.

The Iwahori factorization of `H` and the contraction of the opposite and
Levi factors by the powers of `a` identify the `H`-orbit of `π(aⁿ) v`
with its orbit under the trace `H ∩ U`. The compact projection onto the
`H`-fixed vectors and the normalized average over `H ∩ U` are therefore
the same finite orbit mean, and `compressedAction_pow` identifies the
former with `eₙ v`. The action of the normalized indicator of `H ∩ U` in
the Hecke algebra computes the latter, and after applying `L` it becomes
a Bochner integral. Multiplying by the mass `μ(H ∩ U)` gives the
unnormalized integral.

[Waldspurger (2003), VI.4.1, printed p. 307](https://doi.org/10.1017/S1474748003000082)
