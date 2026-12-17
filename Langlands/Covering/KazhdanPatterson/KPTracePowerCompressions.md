# Removing the infinite factors from compression sums

This is a conditional form of the archimedean separation step between the spectral identities in Flicker–Kazhdan (1986), §20. The finite tests have an arbitrary common index type $I$. Write $A(t)$ and $B(t,i)$ for the finite coefficients on the linear side and in the covering summand $i$.

`PowerCompressions` requires, for each $t$ and each odd index $2k+1$, a covering tensor family with the prescribed infinite factors at this index and an operator with two properties. Its `CompressionSum` has value $p A(t)$ times the corresponding linear infinite trace. Each compression trace equals $q B(t,i)z$ whenever $z$ is an `ArchBlockValue` of that summand. Both normalizations and the summands are fixed as $t,k$ vary.

`PowerCompressions.extract` assumes $p,q\ne0$, finite quotient measure and Borel Haar measure for the infinite block, and the scaled families `KPTraceLinearPowers` and `CoverPowers`. It gives a single $d\ne0$ and multiplicities $m_i\in\mathbb N$ such that for every $t$ the family $m_i d B(t,i)$ sums to $A(t)$ in the sense of `HasSum`.

The proof obtains a linear power sequence $u$ with $u_1\ne0$ and a covering power sequence for each summand. Taking the maximum of the two bounds gives a common spectral bound. The two scaled power laws multiply $p$ and $q$ by fixed positive numbers. The given compression formulas now supply all the power identities of `KPTracePowerValues.extract`, which isolates a single nonzero spectral value simultaneously for all $t$. No construction of the input families is assumed in the definition of the compression formulas.
