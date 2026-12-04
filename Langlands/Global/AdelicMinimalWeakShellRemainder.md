# Weak remainder data on the minimal shell

## Setting

Fix a standard parabolic family of the connected reductive group \(G\) over the number field \(F\). Let \(J=\emptyset\) be the minimal standard index, with parabolic \(P_0\), Levi \(M_0\) and inclusion \(\iota_0:M_0\to G\). Let \(K\subset G(\mathbb A)\) be an Iwasawa compact for \(P_0\) (`IsIwasawaCompact`), \(C\) compact Siegel factors, \(T_0\) a base point, \(\rho\) a matrix representation of \(G\), and fix the smooth archimedean structure of \(G\) with its differential commutator. Write \(Y=P_0(F)\backslash G(\mathbb A)^1\) for the quotient by the image of the norm-one rational points of \(P_0\), with its quotient Haar measure. Write \(\delta_0^{1/2}(g)\) for the minimal-shell half-modulus `minimalShellHalfModulus`, and the shell points, truncation sectors and regular cutoffs as in `characteristicShellPoints`, `truncationSector` and `IsRegularTruncationParameter`.

## Statement

`MinimalWeakShellRemainderStatement` assumes

1. \(C\) is a rational covering (`IsRationalCovering`, Delorme (7.1)) and the preimage of \(K\) in \(M_0(\mathbb A)\) is a maximal compact subgroup;
2. \(\mathrm{vol}\) is a coroot Haar weight (`IsTruncationHaarWeight`): for every standard index the relative coroot product measure, multiplied by \(\mathrm{vol}\), is pushed by the Iwasawa coordinates to Haar measure on \(G(\mathbb A)^1\);
3. \(e_T:V_T\cong\mathbb R^m\) is a linear isomorphism, and \(U_x\) (\(x\in\mathbb R^n\)) and \(V_0\) are functions on \(G(\mathbb A)\) that are left invariant under \(G(F)\);
4. for each \(x\), the pairing data \(\mathrm{data}_x\), a unitary pairing expansion for every standard index, describe the extended pairings of the weak constant terms of \(U_x\) and \(V_0\) at the unit central translate (`IsWeakConstantTermPairingExpansion`);
5. for each \(x\), every weak constant term \(\chi\) of \(U_x\) along \(P_0\) equals the twist sum \(\sum_{\lambda\in s}(v_\lambda)_\lambda\) of any square-integrable twist decomposition \((s,v)\) of \(\chi\) along \(P_0\);
6. there is \(R_g\) such that for every margin \(\delta>0\) and bounded \(B_0\subset\mathbb R^n\) there are \(M_b>0\), \(\varepsilon>0\) and \(p\) with the four pointwise shell bounds on the minimal shell. That is, for \(x\in B_0\), weak constant terms \(\chi,\chi_\Phi\) of \(U_x,V_0\) along \(P_0\), sector points \(t,s\) with \(e_T^{-1}t\) \(R_g\)-regular and \(\|s\|\le\|t\|\), and shell points \(g\): the values \(|U_x(g)|\) and \(|V_0(g)|\) are at most \(|\delta_0^{1/2}(g)|M_b(1+\|t\|)^p\), and the differences \(|U_x(g)-\chi(g)|\) and \(|V_0(g)-\chi_\Phi(g)|\) are at most \(|\delta_0^{1/2}(g)|M_be^{-\varepsilon\|t\|}\).

It concludes that there is \(R_m\) such that for every \(\delta>0\) and bounded \(B_0\), the minimal shell has weak remainder data (`HasWeakShellRemainderData`, Delorme (7.17), (7.18), (7.22)) for \(R_m\), \(\mathrm{vol}\), the functions \(q\mapsto U_x(g_q)\) and \(q\mapsto V_0(g_q)\) on \(G(F)\backslash G(\mathbb A)^1\) evaluated at chosen norm-one representatives \(g_q\), and \(\mathrm{data}\). Concretely, there are functions \(u_{0,x},v_0\) on \(Y\) and constants \(M,\varepsilon>0\), \(p\), \(B\ge0\), \(\varepsilon'>0\) satisfying two conditions. First, at every shell point the four pointwise bounds hold with \(u_{0,x},v_0\) in place of the weak terms. Second, the integral of \(u_{0,x}\overline{v_0}\) over the lifted shell, minus the \(\mathrm{vol}\)-weighted relative face integrals of \(\mathrm{data}_x\), has norm at most \(Be^{-\varepsilon'\|t\|}\).

## Proof

`minimalWeakShellRemainder` takes \(R_m=\max(R_g,\sum_\alpha|\alpha(T_0)|)\), so every simple root value of \(T_0\) is at most \(R_m\).

- From hypothesis 4 at \(J=\emptyset\) it chooses, for every \(x\), weak constant terms \(\chi_x\) of \(U_x\) and \(\chi_{\Phi,x}\) of \(V_0\), and a square-integrable twist decomposition of \(\chi_x\) whose normalized pairings with \(\chi_{\Phi,x}\) are given by \(\mathrm{data}_x\) at \(J\). Weak constant terms are unique, so \(\chi_{\Phi,x}=\psi\) does not depend on \(x\).
- The weak terms are automorphic for \(U_0(\mathbb A)M_0(F)\), which contains the rational points of \(P_0\) (`rationalImage_le_parabolicQuotientSubgroup`). Hence \(\chi_x\) and \(\psi\) descend to continuous functions \(u_{0,x},v_0\) on \(Y\), and these are invariant under the radical in the shell coordinates (`characteristicShellCoordinates_radical_invariant`). The quotient \(Y\) is Borel because the rational subgroup is discrete (`LeftCosetSpace.discreteQuotientBorelSpace`), so these functions are measurable.
- The pointwise bounds for \(U_x\), \(V_0\) and their weak terms transfer to the representatives \(g_q\) by rational invariance, and give the first part of the remainder data.
- Hypothesis 5 identifies \(\chi_x\) with its twist sum, so the normalized pairing of \(\chi_x\) with \(\psi\) at the split point with coordinates \(y\) equals \(\mathrm{data}_x(y)\) (the unit central translate is the identity). Rewriting the normalized shell slice of \(u_{0,x}\overline{v_0}\) as \(\delta_{P_0}^{1/2}(b_y)^{-2}\) times the pairing integrand `squareIntegrablePairingIntegrand` shows that its integral over \(K\times M_0(F)\backslash M_0(\mathbb A)^1\) equals \(\mathrm{data}_x(y)\) for every \(y\).
- On the shell, \(|\chi_x(g)|\) and \(|\psi(g)|\) are at most \(|\delta_0^{1/2}(g)|L\) with \(L=M_b(1+\|t\|)^p+M_b\), by the triangle inequality and \(e^{-\varepsilon\|t\|}\le1\). `characteristicShellErrorIntegral_of_onPoints` then gives integrability of \(u_{0,x}\overline{v_0}\) on the lifted shell.
- `minimalShellLeviModelIntegrals` gives the fibrewise and compact integrability of the normalized slice over the split shell and computes its integral as the diagonal relative face integral of \(\mathrm{data}_x\). By `characteristicLeviHeightRegion_bot_eq_univ` the Levi height region is the whole norm-one quotient, so the Levi model error is zero.
- `weakShellRemainderData_of_leviModel` combines these inputs: the pointwise bounds, measurability, radical invariance, the Levi model with error \(0\) and the integral identity. Since the only standard index \(I\le\emptyset\) is \(\emptyset\) itself, the face sum reduces to the diagonal term. This yields the remainder data with the coroot Haar weight \(\mathrm{vol}\).

## Source

This is the minimal-shell comparison in the proof of Delorme's Lemma 7.2, journal pp. 25–29, (7.13)–(7.23). [Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107)
