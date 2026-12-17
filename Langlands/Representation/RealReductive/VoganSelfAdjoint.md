# Self-adjoint grading directions

`VoganLieResolution.selfAdjointDerived R` is the real subspace of the complex derived Lie algebra fixed by the conjugate-linear adjoint. This internal construction relates real gradings to the compact and split parts of an inducing Cartan.

`RealGrading.selfAdjoint` considers a Cartan element $X$ in the derived algebra whose adjoint $Y=X^\dagger$ belongs to the same subalgebra. For a simultaneous weight vector $b$, cyclic invariance of the complex trace form and compatibility of the adjoint with brackets give
\[
 w(Y) T(b,b^\dagger)=\overline{w(X)} T(b,b^\dagger).
\]
The pairing factor is nonzero by positivity, and $w(X)$ is real by assumption. Thus $Y-X$ centralizes a basis. The adjoint preserves the derived algebra by the bracket identity and induction over the span of brackets. The center and derived algebra intersect trivially, giving $Y=X$.

`coefficient_mem_derived` uses compatibility of the derived series with scalar extension. Applying any real-linear functional to the complex scalar in a derived element gives an element of the real derived algebra.
