# Positive-depth character propagation

`positiveDepthCharacterPropagation_of_finiteIndex` proves
`PositiveDepthCharacterPropagationStatement`, the character case of BK93
(8.1.7). Write `m = j+1`, `H = H^m(β,𝔄)`, `J = J^m(β,𝔄)`,
and `ζ = θ ψ_c` on `H`. The trace twist is trivial on `U^{m+1}`.
Consequently a self-intertwiner of `ζ` also intertwines the restriction
of `θ` to `H^{m+1}`. Forward restriction puts that character in
`C(𝔄,m,β)`, and `positiveDepthIntertwining` puts its intertwiners
in `U^m` inside `J`. The simple-character normalizer and the
complementary-depth trace identity show that `J` preserves `ζ`.

Commutators of elements of `J` belong to `H^{2m} ⊆ H^{m+1}`. Their
values under `ζ` are therefore their values under `θ`, to which the
nondegenerate pairing of `simpleCharacterPairing` applies. Each element
of `J` outside `H` has a commutator on which `ζ` is nontrivial.

A finite-index normal subgroup in the kernel of a contained character fixes
the orbit span of the corresponding eigenvector. Both the contained character
and a character agreeing on the overlap descend to subgroup images in the
finite quotient. The quotient preimage of the contained character's domain is
that domain itself, so the normalizer, intertwining and commutator hypotheses
pass to the quotient. In this application a sufficiently deep congruence
subgroup of `U^m` is contained in `H` and in the kernel of `ζ`. The restriction
of the matching character to its intersection with that congruence subgroup
is trivial, so its quotient image is available for any subgroup `K ≤ U^m`.
`finiteCharacterPropagation` then gives a nonzero eigenvector in the
original orbit span.

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact
open subgroups*, Annals of Mathematics Studies 129, 1993, Proposition
(8.1.7) with (8.1.8)–(8.1.9), printed pp. 270–271 (PDF pp. 282–283),
`bushnell-kutzko-1993-admissible-dual-gln`.
