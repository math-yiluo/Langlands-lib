# Cancellation of compact averages in contracting Gauss coordinates

Let \(F\) be a nontrivially normed field that is a proper metric space and \(A\) a finite-dimensional normed \(F\)-algebra with ultrametric distance and its Borel σ-algebra. Let \(e\) be an idempotent of \(A\). The Levi is the centralizer of \(e\), the upper corner is \(eA(1-e)\) and the lower corner is \((1-e)Ae\), each with the norm induced from \(A\). `idempotentCompactAverageCancellation` proves `IdempotentCompactAverageCancellationStatement F e`: for every compact subset \(Y\) of the Levi and every Schwartz–Bruhat test \(f\) on \(A\) there is a constant \(C\ge 1\), chosen from \(Y\) and \(f\) before any of the following data, such that the average

\[
\int_H f\bigl(c\,a\,k\,y\,k^{-1}a^{-1}c^{-1}\bigr)\,d\nu(k)
\]

vanishes whenever the data satisfy all of the following conditions.

- \(y\in Y\) is regular in \(A\), meaning that its value in \(A\) lies in `regularSet F A`, and \(\eta_A(y)\) is `adjointEta F (y : A)`.
- \(H\) is a subgroup of the unit group of \(A\) that is compact and second countable in the induced topology, with its Borel σ-algebra, and \(\nu\) is a finite right-invariant measure on \(H\).
- \(\mu\) is an additive Haar measure on the upper corner, \(c\) is a unit of \(A\) and \(a\) is a unit of the Levi.
- Every \(k\in H\) has Gauss coordinates: a lower-corner element \(l_k\), a Levi unit \(m_k\) and an upper-corner element \(n_k\) with \(k=(1+l_k)\,m_k\,(1+n_k)\). No regularity of these coordinates in \(k\) is assumed. Write \(b_k=c\,a\,(1+l_k)\,a^{-1}\).
- \(r>0\) and \(1-t\in H\) for every \(t\) in the upper corner with \(\|t\|\le r\).
- \(\delta\ge 0\) and \(\|a^{-1}za\|\le\delta\|z\|\) for every \(z\) in the upper corner.
- \(B\ge 0\) and \(\|b_k\|\,\|b_k^{-1}\|\le B\) for every \(k\in H\).
- \(M\ge 0\) and \(\|m_k\|\,\|m_k^{-1}\|\le M\) for every \(k\in H\).
- \(C\,\delta\,B\,M\le\|\eta_A(y)\|\,r\).
- For every unit \(d\) of \(A\), the integral \(\int f\bigl(d(1-z)\,y\,(1+z)d^{-1}\bigr)\,d\mu(z)\) over the whole upper corner is zero.

The last hypothesis is required for every outer unit \(d\) and not only for \(d=1\): the proof applies it to the units \(b_k\,a\,m_k\). The Haar hypothesis on \(\mu\) cannot be dropped. With the zero measure on the upper corner every complete-fiber integral vanishes, while for \(A=F\), \(e=0\), the trivial group \(H\) with the point mass \(\nu\), \(c=a=1\), \(\delta=0\) and \(f(y)\ne 0\) all other hypotheses hold and the average is \(f(y)\ne 0\).

The constant \(C\) is the one of `idempotentFiberSupportBound` for the compact set \(Y\) and the support of \(f\). For \(k\in H\) and \(t\) in the upper corner, moving the lower factor across \(a\) gives

\[
c\,a\,k\,(1-t)=b_k\,a\,m_k\,(1+n_k)(1-t)=b_k\,a\,m_k\,\bigl(1-(t-n_k)\bigr).
\]

So the function \(t\mapsto f\) of the conjugate of \(y\) by \(c\,a\,k\,(1-t)\) is the translate by \(n_k\) of \(G_k(z)=f\) of the conjugate of \(y\) by \(b_k\,a\,m_k\,(1-z)\). Conjugating \(y\) by \(1-z\) gives the affine point \(y+[y,z]\), so the support bound gives \(\|\eta_A(y)\|\,\|z\|\le C\,\delta\,B\,M\) on the support of \(G_k\). By the displayed inequality and \(\eta_A(y)\ne 0\), the support of \(G_k\) lies in the closed ball of radius \(r\). Its total integral is zero by the vanishing hypothesis with \(d=b_k\,a\,m_k\). The ultrametric translated-ball lemma `setIntegral_translate_eq_zero_of_support_ball` then gives zero for the integral of \(t\mapsto G_k(t-n_k)\) over the ball of radius \(r\). Finally `compactFiberCancellation` applies: the kernel \((k,t)\mapsto f\) of the conjugate of \(y\) by \(c\,a\,k\,(1-t)\) is continuous, for \(\|t\|\le r\) it is the right translate by \(1-t\in H\) of the integrand of the average, and its ball integrals vanish. Fubini, right invariance of \(\nu\) and the positive finite Haar mass of the ball give the vanishing of the average.

This is the contracting-coordinate step of Harish-Chandra, *Harmonic analysis on reductive \(p\)-adic groups*, Part VIII §8, Lemmas 54–57, printed pp. 120–125. The source works with a triangular decomposition and the upper-unipotent subgroup. The statement here is the derived Lie algebra version for the two corners of a single idempotent, with the support condition made quantitative through \(\delta\), \(B\), \(M\), \(r\) and \(\eta_A(y)\).
