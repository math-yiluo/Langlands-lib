# Determinant distributions on rectangular matrix tests

Let \(K\) be \(\mathbb R\) or \(\mathbb C\), with Haar modulus \(|\cdot|_K\). For \(b>0\), take a jointly smooth test \(\Phi(u,A,Y)\) with \(A\in M_b(K)\) and \(Y\in M_{b,a}(K)\). The test is entire in \(u\) for each \((A,Y)\), and a common compact set in \((A,Y)\) contains the support for every \(u\). Let \(d\eta(A)\) be additive square matrix measure on \(GL_b(K)\) weighted by \(|\det A|_K^{-b}\), and let \(d\rho\) be additive Haar measure on \(M_{b,a}(K)\).

`rectangularDeterminantTestFamily` gives the jointly entire continuation in \((u,z)\) of the product of the consecutive reciprocal Gamma factors with
\[
\int_{GL_b(K)\times M_{b,a}(K)}
  |\det A|_K^{b+a}\,\Phi(u,A,AX)\,w_z(A)\,d(\eta\otimes\rho)(A,X).
\]
The integral is absolutely convergent for \(\operatorname{Re}z>0\). Over \(\mathbb R\), \(w_z(A)=\operatorname{sgn}(\det A)^e|\det A|^z\), with factors \(\Gamma_{\mathbb R}(z+j+e)^{-1}\) for \(1\le j\le b\). Over \(\mathbb C\), \(w_z(A)=(\det A/|\det A|)^m|\det A|^{2z}\), with factors \(\Gamma_{\mathbb C}(z+j+|m|/2)^{-1}\).

The proof applies `rectangularDeterminantChangeOfVariables` and Fubini to express the integral as the square determinant integral with test \(F(u,A)=\int\Phi(u,A,Y)\,d\rho(Y)\). Differentiation under the integral shows that \(F\) is jointly smooth and entire in \(u\). Its support lies in the projection of the common compact set. The square determinant test-family theorems then give the continuation. This calculation uses the determinant distribution with consecutive Gamma factors in Olshanskii's Lemma 1.2(a) and the form of the compact matrix integral in §5.5.
