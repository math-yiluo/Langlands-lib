# Upper Whittaker character of a complete linear flag

For the complete linear flag the Levi Weyl group is trivial. Thus the
representative in the Jacquet integral of AGIKMS, arXiv:2410.13504v3,
§1.8, is the signed lift of the longest permutation. This module
computes its effect on the opposite character used for the simple
steps of the comparison.

Write \(i^*=n-1-i\) with indices starting at zero. `long_exponent`
counts the inversions beginning at \(i\) by reversal and obtains
\(i^*\). With \(c_i=(-1)^{i^*}\) and \(w=\texttt{longLift}\), the
identity \(Yw=wX\) for \(Y=wXw^{-1}\) gives
\[
  Y_{i^*,j^*}c_j=c_i X_{ij}.
\]
The signs are units, so triangularity reverses and the diagonal
entries are permuted. `FlagPair.long_transports` deduces that \(w\)
maps the lower unipotent onto the upper unipotent when the ambient
matrix realization is the identity.

Consecutive signs are opposite. Hence `long_step` gives
\(Y_{(i+1)^*,i^*}=-X_{i+1,i}\). `FlagPair.upperCharacter` transports
the lower character along \(w\). Reindexing adjacent pairs by the
involution \((i,j)\mapsto(j^*,i^*)\) cancels the minus sign in the
lower coordinate. `upperCharacter_apply` evaluates the resulting
character at \(Y\) as
\[
  \psi\left(\sum_{j=i+1}Y_{ij}\right).
\]
The sum over adjacent pairs also covers ranks zero and one.

`glReal_upperPositions` and `glComplex_upperPositions` move the entire
chamber systems by this compact lift. They use the real nonzero scale
and its image in the complex field respectively. The signed lower
root tests with respect to the moved representatives follow from
`Transports.move_positions`.
