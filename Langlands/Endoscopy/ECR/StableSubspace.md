# Restricting the Jacquet operator to stable formal characters

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C.3](https://arxiv.org/abs/2410.13504v3) uses finite combinations of characters as a complexification of the Grothendieck group. The vertical maps in the first diagram are ordinary and twisted derivatives. The ordinary derivative acts on the stable subspace. This module realizes the ordinary coordinates of `TwistedJacquet` directly from one endomorphism on natural multiplicities.

## Ordinary coordinates

Let $U$ index labels across ranks. For a natural linear endomorphism $F$ of $U\to_0\mathbb N$, `DerivativeRank.complexEnd` is the complex linear extension prescribed on basis vectors by $[a]\mapsto F[a]$, casting each multiplicity to a complex number. `complexEnd_apply` proves compatibility with casting on every finite multiset by induction using addition and singletons. Iterating on a basis vector and dividing by $k!$ proves `project_divided`. The output restricted to an embedded target rank is exactly `DerivativeRank.coeff`. No support or integrality hypothesis is needed to compute this restriction.

`packet` includes all source occurrences through an embedding of labels. Restricting back along the same embedding gives `PairedPacket.packetVector` at zero since every pairing evaluates to one there. Repeated occurrences are allowed.

## Stable restriction

`StableSubspace` supplies a submodule of complex formal characters invariant under `complexEnd F`, a twisted space and derivative, and an injective linear map on the submodule intertwining the two one-step operators. In `read_divided`, powers of the restriction agree with restrictions of the powers. Substituting the source packet and applying `project_divided` term by term computes the image in any specified rank.

Given membership of the two packet sums, the two endpoint transfer equalities of (ECR1), and the twisted calculation in orders $k$ and $k+1$, `diagram` constructs a `TwistedJacquet` with the ordinary coefficient identities in both ranks. This can be used in `DerivativeRank.stable` with the additional one-step induction, support, integrality and multiplicity hypotheses there. The module assumes the stable submodule and twisted transfer data and does not identify them with distributions for particular groups.
