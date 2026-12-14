# Trace coordinates on Hermitian levels

For a rational basis $c$ of the symmetric elements, `traceLevelTuple` records a value $u$ in the extended algebra by the tuple of regular traces $\operatorname{Tr}(c_i u)$. `frameLevelRow` joins these tuples for the real and finite values of the Hermitian form. Pairing this row against the ordinary basis coordinates of a symmetric unit gives the character `adelicFramePhase`. This follows by expanding the unit in the basis and extending scalars in the trace calculation.

For a simple finite-dimensional rational algebra, `levelTraceCoordinates` identifies the symmetric elements with rational tuples by these traces. If a symmetric $x$ pairs trivially with every symmetric element, pair it with $y+\sigma y$. The two terms agree by invariance of the regular trace under the involution and cyclicity. Thus $x$ pairs trivially with every element, so nondegeneracy on the full algebra gives $x=0$. Equality of dimensions gives the isomorphism. The trace formula commutes with scalar extension and sends each rational level to its diagonal row.

`nonzeroFrequencyEquiv` uses the additional hypothesis that every nonzero symmetric element is a unit. Under that hypothesis the symmetric unit frequencies are in bijection with all nonzero rational rows. This step is separate from the trace duality argument.
