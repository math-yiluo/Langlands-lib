# Character propagation over a finite group by averaging

`FiniteCharacterPropagationStatement` concerns a complex representation of a
finite group `G`, subgroups `H`, `J` and `K`, and characters `ζ` of `H` and `χ`
of `K`. The subgroup `J` preserves `H` and `ζ`, and contains every
self-intertwiner of `ζ` in `G`. For each `k` in `J` outside `H`, some `j` in
`J` has `[j,k]` in `H` with `ζ([j,k]) ≠ 1`. If the representation has a
nonzero `ζ`-eigenvector and `χ` agrees with `ζ` on `K ∩ H`, it has a nonzero
`χ`-eigenvector.

`finiteCharacterPropagation` uses the unnormalized character sums `P` for
`ζ` and `Q` for `χ`. The sum `Q` has image in the `χ`-eigenspace. For an
element `k` outside the self-intertwining set, a mismatch on the overlap
makes `P ρ(k) P` vanish. For `k` in `J` outside `H`, conjugation by a `j`
with `ζ([j,k]) ≠ 1` scales `P ρ(k) P` by that value. The sum of conjugates
over `J` therefore vanishes. For `k` in `K ∩ H`, the matching character
values give a contribution of `|J| P²` to the sum of conjugates of `P Q P`.
The total is `|J| |K ∩ H| P²`, which is nonzero on the supplied
`ζ`-eigenvector. Thus `Q` has nonzero image.

This is the finite-group character implication in the proof of Proposition
(8.1.7) of C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via
compact open subgroups*, Annals of Mathematics Studies 129, 1993, printed
pp. 270–271 (PDF pp. 282–283), `bushnell-kutzko-1993-admissible-dual-gln`.
The source uses uniqueness in Lemma (8.1.8) and Mackey restriction. The
averaging calculation uses the same intertwining and commutator hypotheses
and applies to arbitrary carriers of the complex representation.
