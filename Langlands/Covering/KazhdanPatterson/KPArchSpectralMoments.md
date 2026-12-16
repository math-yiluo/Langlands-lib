# Finite spectral comparison for archimedean moments

`FiniteTraceReplacement S x L L'` is a condition on two systems of local
trace functions on a common set of tests. Whenever finite linear combinations
from the two systems agree on all tests in $S$, they agree at $x$. It is the
local input for replacing regular tests by a spherical test.

`HasSpectralMoments H L M` means that the moments have the form
$M(x,k)=\operatorname{Tr}(A(x)T^{k+1})$ for a symmetric trace-class operator
$T$ on $H$. On every nonzero eigenspace the trace of the compression of
$A(x)$ must be a finite linear combination of the $L_i(x)$. The coefficients
and the finite set may depend on the eigenvalue and are uniform in $x$.

`IsScaledPowerFamily.spectralMoments` constructs such data at a common
finite level. It assumes an invariant Hilbert sum, a symmetric level operator
$P$ commuting with the infinite action, trace class of $P X_1$, and finite
test operators with $Y(x)P=Y(x)$. The $X_j$ are the integrated powers under
an inversion-invariant Haar measure. The required summand traces of
$Y(x) X_{2k+1}$ factor as $L_i(x)C_i(k)$. The proof substitutes the level
operator moment identity with $T=a^{-1}P X_1$ and $A(x)=aY(x)$ and applies
`TraceFormula.finiteSmoothingTraceExpansion` on the invariant summands.

`HasSpectralMoments.compare` applies `TraceFormula.compactOperatorTraceReplacement`
to equality of all the moments on $S$. Its nonzero eigenspace condition
follows by applying `FiniteTraceReplacement` to the two finite expansions.
The resulting equality at $x$ is for $k=0$, corresponding to two convolution
factors in the construction above. `compare_mul` allows a common scalar
between the two sides. This follows by scaling the second system of operators
and the coefficients of its finite expansions, using finite dimensionality
of the nonzero eigenspaces for linearity of the compressed trace.
