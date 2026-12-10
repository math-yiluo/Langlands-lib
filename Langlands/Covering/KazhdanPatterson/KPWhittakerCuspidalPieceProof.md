# The cuspidal bottom piece of a covered mirabolic representation

The theorem `kpWhittakerCuspidalPiece` proves `KPWhittakerCuspidalPieceStatement`. It restricts
the smooth representation to the preimage of the mirabolic group. `kpMirabolicCover` packages
the open projection and the conjugation law of the canonical upper unipotent splitting for
`MirabolicRank.exists_translatesInCuts`. `kpMirabolicCover_isWhittakerForm` gives the required
transformation law because the canonical lift projects to the original upper unipotent matrix.

The rank induction gives a vector with nonzero Whittaker value whose translates lie in the ambient relation space for every two-block radical. The proof takes the span of the mirabolic orbit of that vector. Each radical lies in the mirabolic preimage and is a limit of compact subgroups. Exactness for smooth coinvariants then expresses every vector in the span as a combination of relations with both vector entries in the span itself.

The target is the cuspidal property in Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 123, registered as `kazhdan-patterson-1984-metaplectic-forms` (SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`). The column induction implements the mirabolic method of Bernstein and Zelevinsky, *Induced representations of reductive p-adic groups I*, §3.1–3.5, pp. 450–452, registered as `bernstein-zelevinsky-1977-induced-i` (SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`).
