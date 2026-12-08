# The split-rank bound for unitary groups

`Langlands.RealReductive.UnitarySplitRankOneStatement` states that
`unitaryGroup n p` satisfies `HasSplitRankAtMostOne` for every `n p : ℕ`
with `p ≤ 1` or `n ≤ p + 1`. For `p ≤ n` the form has signature
`(p, n − p)`, and the bound includes both definite signatures. For
`n ≤ p` the signature matrix in `unitaryGroup` is the identity.

The statement uses the unitary example in N. R. Wallach, *Real Reductive
Groups I* (1988), §2.1.2 (7), printed p. 43, and the description of the split
part of a θ-stable Cartan in §2.3.4, printed pp. 57–58. The rank bound comes
from the Hermitian off-diagonal matrices in `𝔭`. When one side of the
signature has size one, commutation forces any two such matrices with one
nonzero to be real proportional. In the definite case `𝔭` is zero.
