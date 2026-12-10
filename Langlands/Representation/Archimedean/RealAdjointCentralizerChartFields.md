# Moving vector fields on an affine real adjoint centralizer chart

Write \(Z=\ker\operatorname{ad}s\) and \(P=\operatorname{im}\operatorname{ad}s\). When \(\operatorname{ad}s\) is semisimple, `realAdjointCentralizerSplit` gives the direct-sum equivalence \(Z\times P\to L\). The transverse action of \(x\in Z\) is \(\operatorname{ad}x|_P\), and `realAdjointCentralizerTransverseInverse` is smooth on its invertible locus. This follows by composing continuous linear dependence on \(x\) with smooth operator inversion.

On an affine chart \(e(q,z)=A(q)(s+z)\), `realAdjointMovedVector` sends a fixed direction \(w\) to \(A(q)w\). Its derivative is the adjoint field obtained by differentiating the parameter product \(A\). For \(w\in Z\), the coordinate expression of the field is the constant vertical vector \((0,w)\). For \(w\in P\), let \((u,v)\) be its coordinate expression and let \(a\in L\) be the parameter of the orbit derivative in the original slice, so
\[
w=v+[a,s+z].
\]
The centralizer part of \(a\) brackets with \(s+z\) into \(Z\), and its transverse part brackets into \(P\). The transverse equation determines that part as \(-(\operatorname{ad}(s+z)|_P)^{-1}w\). This is the identity in `chartVectorField_realAdjointMovedVector_transverse`.
