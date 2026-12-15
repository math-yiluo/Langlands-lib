# The trace on the noncompact nilradical

Write $U$ for the positive grading spaces and $V$ for their intersection
with the $-1$ eigenspace of the Cartan involution. Stability of the root set
under the involution gives stability of $U$. The map `noncompactProjection`
from $U$ to $V$ is $(1-\theta)/2$ and is a left inverse to the inclusion.

For a complex Cartan element $X$ whose adjoint action on $V$ is given by an
endomorphism $f$, `trace_noncompact` computes
\[
 \operatorname{tr}_V(f)=\rho(\mathfrak u)(X)+\rho_m(X)-2\rho_{m\cap k}(X).
\]
Cyclicity of the trace gives the same value on $U$ after composing with the
projection on the input and the inclusion on the output. Take the root basis
from `VoganNilradicalBasis`. For a root moved by the involution, the transformed
vector lies in another root line and contributes zero to the corresponding
diagonal entry, leaving $\alpha(X)/2$. For a compact imaginary root the
projection is zero, and for a noncompact imaginary root it is the identity,
giving $\alpha(X)$. Expressing all three half-sums over `nilRoots` by
`positiveImaginary_iff` and `nil_halfSum` gives the identity. This is the
trace needed for the determinant correction in `HasCompactCharacter`.
