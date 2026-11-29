# Intertwining inside a unit filtration subgroup

`PositiveDepthIntertwiningStatement` gives the character intertwining inclusion
used in the proof of BK93 (8.1.8). For a simple stratum `[𝔄,n,0,β]` and an
admissible index `m ≥ 1`, a unit in `U^m(𝔄)` intertwining a simple character in
`C(𝔄,m,β)` belongs to `J^m(β,𝔄)`. Here admissibility means `m < n` and
`m < −k₀(β,𝔄)`. In the scalar case the second bound is automatic.

`positiveDepthIntertwining` proceeds by induction on the chosen defining
sequence. When `2m` is at most the finite critical depth, the inclusion is
`simpleJGroup_eq_selfIntertwining_inter`. For scalar `β` the positive-depth
`J` lattice is the full filtration step. At a nonscalar terminal term of
critical depth `r = n` with `2m > r`, the `J` cutoff is at most `m`, which
again gives the full step.

For a nonterminal term with `2m > r = −k₀(β,𝔄)`, the successor parameter
`γ` computes both `J^m` and `H^{m+1}`. The character for `β` is a character
for `γ` on `H^{m+1}` multiplied by `ψ_{β−γ}`. A unit of `U^m` fixes this
trace factor under conjugation on `H^{m+1}` by the complementary-depth
formula, since `β−γ ∈ 𝔓^{−r}` and `m+(m+1)−r ≥ 1`. Cancellation transfers
intertwining to the character for `γ`, to which the induction applies.

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact
open subgroups*, Annals of Mathematics Studies 129, 1993, (3.1.10), (3.3.2)
and the proof of (8.1.8) with (8.1.9), printed pp. 93–94, 105 and 270–271
(PDF pp. 105–106, 117 and 282–283),
`bushnell-kutzko-1993-admissible-dual-gln`.
