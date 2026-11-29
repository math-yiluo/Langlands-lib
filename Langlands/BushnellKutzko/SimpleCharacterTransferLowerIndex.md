# Matching simple characters at a lower normalized index

`SimpleCharacterTransferLowerIndexStatement` gives the simple-character
matching used in both depth-lowering cases of BK93 (8.1.5). Two simple
strata share the coefficient `β`, and their chain periods are `e₁` and
`e₂`. The original character has index `a` at most the first stratum's
index. The second stratum has index `b`, with `b e₁ < (a+1)e₂`. For any
supplied defining sequences, the statement gives a simple character at
index `b` agreeing with the original character on the subgroup intersection.

`simpleCharacterTransferLowerIndex` first divides the two chain periods
by the common ramification index of `F[β]/F`, giving the relative periods
`d₁` and `d₂`. The inequality implies `i = d₁ ⌊b/d₂⌋ ≤ a`. Repeated
surjectivity of successive restriction extends the original character to
index `i`. Reindexing the first stratum retains the coefficient, chain,
level and defining-sequence tail. The division identities give
`⌊i/d₁⌋ = ⌊b/d₂⌋`, so the transfer theorem applies to this extension.
Restricting the agreement to the original subgroup gives the result.

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact
open subgroups*, Annals of Mathematics Studies 129, 1993, (3.3.21),
(3.6.1) and the character matching after (8.1.13) and (8.1.14),
`bushnell-kutzko-1993-admissible-dual-gln`.
