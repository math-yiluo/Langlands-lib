# Connected real points of the noncompact unitary instance

`clozelNoncompactUnitaryConnectedRealPoints` proves
`ClozelNoncompactUnitaryConnectedRealPointsStatement` for every natural number
\(n\). The Library's `clozelNoncompactUnitary n` specializes `unitaryGroup`
to matrix size \(n\) and signature parameter \(n-1\). Applying
`unitaryGroupConnectedRealPoints` with those arguments gives both the range
equality and the polynomial-vanishing condition.
