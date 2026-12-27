# Recovering projected support from height cutoffs

The cutoff formula in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), V.1.3, p. 474, uses the image of the
support of the orbital distribution under the ambient height map. In
passing to the orbital normalization of I.2.4, p. 34, a rescaling on the
orbital span must respect this image. `OrbitalHeightSupportStatement` is
a derived criterion for that step.

Let \(K:Y\to A\) be a smooth map of finite dimensional second countable
Hausdorff real manifolds. Let \(O_t\) be complex linear forms on
\(C_c^\infty(Y)\) and \(h_t\in A\). For a smooth compactly supported
complex function \(b\) on \(A\), write \(M_b f=(b\circ K)f\). Assume
\(O_t M_b=b(h_t)O_t\) for all \(t,b\). No independence assumption is made
on the family. Write \(D\) for its algebraic span.

For \(\delta\in D\), the set `orbitalTestSupport` consists of those
points in every neighborhood of which there is a test supported in that
neighborhood on which \(\delta\) is nonzero. The first conclusion is
\[
 a\in K(\operatorname{supp}\delta)
 \quad\Longleftrightarrow\quad
 \delta M_b\ne 0\quad\text{for every } b \text{ equal to } 1
 \text{ near }a .
\]
The image is finite by the finiteness assertion in `OrbitalCutoffStatement`.
Thus a height outside the image can be separated from the entire image
by a single smooth compactly supported cutoff.

Suppose \(e:D\to D\) is injective and complex linear and that \(eO_t\)
obeys the same multiplier identity at \(h_t\) as \(O_t\). The second
conclusion is
\[
 K(\operatorname{supp}e\delta)=K(\operatorname{supp}\delta).
\]
Indeed, multiplication on the test side induces an endomorphism of the
span commuting with \(e\), so the nonvanishing tests above are unchanged.
This includes any invertible diagonal rescaling of the orbital forms,
even for linear combinations with cancellations at a common height.
