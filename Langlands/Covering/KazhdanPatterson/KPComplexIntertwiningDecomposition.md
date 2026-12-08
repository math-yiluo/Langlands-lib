# The intertwining integral of a U(r)-finite flat family

Let \(F\) be a flat family for \(k\) (`IsKPComplexFlatFamily`) whose member \(F_0\) is
\(U(r)\)-finite, and let \(\sigma\) be a permutation. Assume the convergence and holomorphy
statement `KPComplexIntertwiningConvergenceStatement` (Proposition I.6.1 of Kazhdan and Patterson,
*Metaplectic forms*). Then there are finitely many flat families \(G_i\) for
\(k\circ\sigma^{-1}\) and functions \(c_i\) holomorphic on `kpComplexIntertwiningRegion σ` with
\[
I_\sigma(F_s)=\sum_i c_i(s)\,G_i(s\circ\sigma^{-1})
\]
for every \(s\) in that region (`exists_kpComplexIntertwiningIntegral_decomposition`).
Since \(I_\sigma(F_s)\) is not itself a flat family in \(s\), this decomposition is what lets a
continuation of the Jacquet integral, which is known to be holomorphic only along flat families,
be applied to it holomorphically. The statement and its proof are internal to this development and are not taken from the
literature.

## Proof

1. *Finitely many translates.* The right translates \(R(\kappa)F_0\), \(\kappa\in U(r)\), span a
   finite-dimensional space. Choose finitely many of them, \(\varphi=R(\kappa'_\varphi)F_0\), that
   span it (`Submodule.exists_finset_span_eq_linearIndepOn`). Then choose coefficients with
   \(R(\kappa)F_0=\sum_\varphi a_\varphi(\kappa)\,\varphi\).
2. *The same relation in every member.* For every \(s\),
   \(R(\kappa)F_s=\sum_\varphi a_\varphi(\kappa)\,R(\kappa'_\varphi)F_s\). Both sides lie in the
   principal series of \((k,s)\), and on \(U(r)\) they agree with the corresponding functions at
   \(s=0\). A function of the principal series is determined by its restriction to \(U(r)\)
   (`ComplexPrincipalSeriesExtension.eq_of_eqOn_unitary`).
3. *Values on \(U(r)\).* \(I_\sigma\) commutes with right translations and is linear on the
   principal series in its region of convergence (`kpComplexIntertwiningIntegral_sum`). So for
   \(s\) in the region,
   \(I_\sigma(F_s)(\kappa)=\sum_\varphi a_\varphi(\kappa)\,I_\sigma(F_s)(\kappa'_\varphi)\).
   The restrictions \(y_s\) of \(I_\sigma(F_s)\) to \(U(r)\) therefore lie in the
   finite-dimensional span of the functions \(a_\varphi\).
4. *Coordinates.* Choose parameters \(s_b\) whose restrictions \(y_{s_b}\) form a basis of the
   span of all \(y_s\). Extend the coordinate functionals of this basis to linear forms \(L_b\)
   on all functions on \(U(r)\) (`LinearMap.exists_extend`). Put \(c_b(s)=L_b(y_s)\). By step 3,
   \(c_b(s)=\sum_\varphi I_\sigma(F_s)(\kappa'_\varphi)\,L_b(a_\varphi)\), and each
   \(s\mapsto I_\sigma(F_s)(\kappa'_\varphi)\) is holomorphic on the region by the convergence
   statement. So \(c_b\) is holomorphic there.
5. *The families.* Put \(G_b=\)`kpComplexFlatExtension` \((I_\sigma(F_{s_b}))\). This is a flat
   family for \(k\circ\sigma^{-1}\), since \(I_\sigma(F_{s_b})\) is \(U(r)\)-finite
   (`kpComplexIntertwiningIntegral_mem_kFinite`). Its restriction to \(U(r)\) is \(y_{s_b}\).
   Both sides of the identity lie in the principal series of
   \((k\circ\sigma^{-1},s\circ\sigma^{-1})\). Their restrictions to \(U(r)\) are
   \(y_s=\sum_b c_b(s)\,y_{s_b}\), so they are equal.
