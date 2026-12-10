# Transport of a standard Borel intertwining continuation

`KPCoverBorelContinuationFromKPStatement` transports a pointwise meromorphic
continuation of the flat-section intertwining integral in diagonal parameters
to the scheme-theoretic standard Borel operator. The target parameter is
\(\lambda=e(\nu)\), where `kpBorelParameterEquiv` is the diagonal character
parameter equivalence. If the holomorphy domain in diagonal parameters is
\(\Delta\), the transported representative has domain \(e(\Delta)\).

The comparison follows from the flat-section integral and output-height
identity in `KPCoverBorelIntertwiningOperator`. The proof uses
`isKPIntertwiningContinuation_iff_character` to transport agreement on a
sufficiently regular chamber. Unfolding `kpStandardBorelIntertwiningOperator`
then identifies the operator at \(e^{-1}(\lambda)\) with the covering operator at
\(\lambda\). The coordinate comparison
`isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff` transports each
scalar evaluation on the same domain.
