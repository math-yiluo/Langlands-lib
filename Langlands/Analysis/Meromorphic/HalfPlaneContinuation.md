# Meromorphic continuation from a right half-plane

`eventuallyEq_of_dense_eq_halfPlane` compares a function \(S\) that is continuous on a right
half-plane away from the zero set of an analytic function \(P\) with a meromorphic function \(M\).
If \(P\) is nonzero at some point of the half-plane and \(S=M\) on a dense subset wherever
\(P\ne 0\), then \(S=M\) on a punctured neighborhood of each point of the half-plane.

The analytic identity theorem and isolated zeros give a punctured neighborhood where \(P\) is
nonzero. Shrinking it also makes \(M\) analytic there. Continuity extends the assumed equality
from the dense subset to the whole punctured neighborhood.

`exists_meromorphic_eq_halfPlane_of_lt` multiplies by a meromorphic \(L\) and uses \(LS\) to the right of
a vertical line strictly inside the initial half-plane, with \(LM\) everywhere else. The local
agreement shows that the resulting function has the same punctured germ as \(LM\) at every point,
so it is globally meromorphic.

The lemmas use Mathlib's isolated-zero theorem and its punctured-neighborhood characterization of
meromorphicity. They apply when a continued expression is first identified with the convergent
formula after cancellation of an analytic factor.
