# Quantitative support of a contracting upper-corner fiber

Let \(F\) be a complete nontrivially normed field and \(A\) a finite-dimensional normed \(F\)-algebra. Fix an idempotent \(e\) of \(A\). The Levi is the centralizer of \(e\) and the upper corner is \(eA(1-e)\), each with the norm induced from \(A\). Fix a compact subset \(K\) of the Levi and a compact subset \(S\) of \(A\). `idempotentFiberSupportBound` proves `IdempotentFiberSupportBoundStatement F A e`: there is a constant \(C\ge 1\), chosen from \(F\), \(A\), \(e\), \(K\) and \(S\) before any of the following data. Let \(y\in K\) be regular in \(A\), meaning that its value in \(A\) lies in `regularSet F A`, and let \(\eta_A(y)\) be `adjointEta F (y : A)`. Let \(m\) and \(a\) be units of the Levi, \(b\) a unit of \(A\), and \(\delta\ge 0\) a number with \(\|a^{-1}ua\|\le\delta\|u\|\) for every \(u\) in the upper corner. If \(z\) is in the upper corner and the conjugate of the affine point \(y+[y,z]\) by \(m\), then by \(a\), then by \(b\) lies in \(S\), then

\[
\|\eta_A(y)\|\,\|z\|\le C\,\delta\,\|b\|\,\|b^{-1}\|\,\|m\|\,\|m^{-1}\|.
\]

Regularity is taken in \(A\) and not in the Levi. Regularity in \(A\) makes \(\eta_A(y)\) nonzero, so the inequality gives a finite bound on \(\|z\|\). For the diagonal Levi of \(M_2(F)\), a scalar \(y\) is regular in the Levi, but \(\eta_A(y)=0\) and \([y,z]=0\) for every \(z\) in the upper corner. With \(S=\{y\}\) and identity conjugating units the fiber is the whole upper corner, so there is no finite support radius. The displayed inequality holds trivially in this example, and it would fail with the coefficient of the Levi, which is \(1\), in place of \(\eta_A(y)\).

Undo the outer conjugation by \(b\), then apply the upper-corner projection \(x\mapsto ex(1-e)\). The projection kills the Levi coordinate and commutes with conjugation by Levi units. Undoing the \(a\)-conjugation on this corner brings the factor \(\delta\), and undoing the \(m\)-conjugation is bounded by the two norms of \(m\). This bounds \([y,z]\). The estimate of `RegularOffDiagonalBound` for the inverse of the off-diagonal commutator, which is uniform on \(K\) and uses completeness of \(F\) and the coefficient \(\eta_A(y)\), then bounds \(z\).

The support estimate supplies the Lie algebra version of the small upper-unipotent supports in Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §8, Lemmas 54–56.

`IdempotentFiberSupportBoundProperty` gives the underlying proposition before the additional typeclass hypotheses of `IdempotentFiberSupportBoundStatement` are imposed.
