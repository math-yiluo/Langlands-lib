# Trace-normalized real twisted centralizers

`PreservesRealMatrixTrace` says that a real algebra involution on the single complex matrix factor preserves the real part of the trace. `preservesRealMatrixTrace_of_signature` proves this for signature adjunction by cyclicity and conjugate transposition.

For such a trace-preserving involution, `complexPlaceTwistedData_of_regular` constructs `ComplexPlaceTwistedData` for any point with regular twisted norm and any right-invariant Haar measure on the ambient group. The norm need not belong to the unitary group. The centralizer measure has trace density one.

## Origin and proof

The exponential argument adapts `isExpLieAlgebra_unitaryLie` from `UnitaryCartan.LieStructure`. Write $T(X)=δσ(X)δ^{-1}$. The relation $T(X)=-X$ implies commutation with the twisted norm. Exponentiation gives a point of the twisted centralizer since $T$ commutes with the exponential. Conversely, for a small $X$ whose exponential is in the twisted centralizer, the exponentials of $T(X)$ and $-X$ agree. Choose a neighbourhood where the exponential is injective on both images to recover the skew equation.

The nondegeneracy argument adapts `eq_zero_of_re_trace_mul_signatureCentralizer`. For a skew $X$ pairing to zero with every skew element, take any $Y$ commuting with the norm. The identity $T^2(Y)=Y$ follows from `normCentralizerInvolution`, so $Y-T(Y)$ is skew. Trace invariance and reversal of products give $\operatorname{Re}\operatorname{tr}(XT(Y))=-\operatorname{Re}\operatorname{tr}(XY)$. Thus $X$ pairs to zero with the entire commutant. Regularity gives semisimplicity, and `eq_zero_of_re_trace_mul_commutant` gives $X=0$.

Apply `exists_hasTraceDensity_of_isExpLieAlgebra` to the embedded twisted centralizer with the identity isomorphism. The twisted centralizer is closed, so `compatibleMeasureExists` supplies the quotient measure.
