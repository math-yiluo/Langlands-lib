# A convolution left unit for a compact-finite density

`KFiniteDensityLeftUnitStatement` states that for a compact-finite density \(h\) on the maximal compact subgroup \(K\), there is a compact-finite density \(p\) with \((p\,dk)*(h\,dk)=h\,dk\). The Lean statement expresses the equality as composition of the operators `densityOperator` on smooth compactly supported test functions.

This compact convolution identity is derived from the finite translate span in `IsKFiniteDensity`. The functions \(x\mapsto h(x^{-1}k)\) belong to a finite-dimensional space of continuous functions on \(K\). The Haar integral pairing on this space represents evaluation at the identity by a compact-finite weight \(p\), giving the convolution identity at each \(k\).
