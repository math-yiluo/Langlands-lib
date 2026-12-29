# Proof of uniform escape

Choose a continuous invariant \(p\) with \(p(z)\ne p(0)\), and a compact set
\(K\) meeting the orbits of the given family. The strict inequality
\[
 p(w+ab)\ne p(ak)
\]
holds at \((w,a)=(z,0)\) for every \((b,k)\in B\times K\). Its locus is open.
The tube lemma on the compact product provides neighborhoods of \(z\) and
zero for which it holds simultaneously for all these \(b,k\).

Take \(w=ax\). If an orbit point were \(x+b\) with \(b\in B\), its scaled
point would be conjugate to \(ak\) for a representative \(k\in K\), by
linearity of the rational adjoint action. Invariance of \(p\) contradicts
the inequality. Thus the test is identically zero along each such orbit.
Quotient induction shows that the function integrated in the regular
orbital integral is zero. The nonregular branch of `Kernel.J` is zero by
definition.
