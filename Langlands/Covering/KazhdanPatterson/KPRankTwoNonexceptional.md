# Nonexceptional pairs and rank-two principal series

For a pair of characters of the multiplicative group of the field,
`IsRankTwoNonexceptional` means that the quotient of the first by the
second differs from both the residue-normalized absolute value and its
inverse. This specializes the root condition in Kazhdan–Patterson,
Corollary I.2.8, to the only positive root in rank two.

`KPPrincipalSeriesCharacter.rankTwo_irreducible` uses
`kpRootPowerCharacter_apply_eq_div` to identify this quotient for the
coordinate parameters, then applies `kpPrincipalSeriesIrreducibility` to
the zero-twist Steinberg cocycle. The additional twist by the zeroth
power of the determinant pairing leaves this cocycle unchanged.

`KPPrincipalSeriesCharacter.rankTwo_quotient_not_quasicuspidal` works for
any rank-two cocycle in the stated setting. The singleton block parabolic
is proper. If a quotient is quasicuspidal, its normalized Jacquet module
for this parabolic vanishes. By `kpPrincipalSeriesQuotientJacquet` the
quotient vanishes, contradicting irreducibility.

`exists_rankTwo_nonexceptional_lift` assumes the covered induced character
formula. Given a smooth nonexceptional pair trivial on the roots of unity
of order dividing $n$, with irreducible ordinary normalized induction,
`exists_rankTwoParameter` supplies genuine inducing data. The preceding
results give irreducibility and nonquasicuspidality of the genuine
principal series, using the identity quotient. The character identity then
follows from `isKPCharacterLift_rankTwoTransfer`.
