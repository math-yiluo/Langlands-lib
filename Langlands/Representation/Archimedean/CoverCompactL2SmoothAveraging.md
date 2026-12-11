# Smooth Haar averages in the compact picture

`compactLeftRegularAverage` integrates the weighted left regular orbit in
Haar \(L^2(K,V)\) for a compact group \(K\) and a complex Banach space \(V\).
The norm of the integral is bounded by the Haar mass times the supremum
norm of the weight times the norm of the vector. This gives a continuous
bilinear map. Left invariance of Haar measure moves an inverse left
translation of the average to left multiplication in the weight.

On the lifted maximal compact of a finite central cover, a weight smooth
along the compact one-parameter subgroups has all its left word
derivatives in the supremum norm by `CoverCompactLeftWords`. The change of
variables and continuous linearity in the weight give the corresponding
left derivative family in Haar \(L^2\). With Haar probability measure,
`coverCompactL2AverageRepresentative` applies the compact derivative
parametrix to that family. The empty word gives a smooth continuous
representative of the average. Each higher word gives its iterated left
derivative, and the representative at each word depends continuously
and linearly on the original Haar vector.
