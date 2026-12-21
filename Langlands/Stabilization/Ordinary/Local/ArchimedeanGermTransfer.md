# Transfer of radial derivatives at an archimedean place

`Langlands.Stabilization.Ordinary.Local.ArchimedeanGermTransferStatement`
is a local duality and differentiation result. Its motivation is the
appearance of radial derivatives in Arthur, *A stable trace formula I*,
§1, pp. 17–18, and the use of local representatives in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.11, pp. 489–490. It does not require finite-dimensional local test
quotients.

Take orbital families \(A,B\) with matching rows \(m\), test transfer
\(T:A.Q\to B.Q\), and filters \(L,L'\) on their regular indices.
Assume that the supports of the rows shrink from \(L'\) to \(L\) and that
the selected regular target locus detects vanishing over \(L'\). Write
\(D_A,D_B\) for the respective local duals, the algebraic annihilators
of tests with zero germ. Then \(T^*D_B\subseteq D_A\). For fixed test
classes \(f,g\), the evaluations of \(Tf\) and \(g\) agree near the target
class on the selected regular locus if and only if
\[
  (T^*\delta)(f)=\delta(g)\quad(\delta\in D_B).
\]
This is the comparison of representatives one can use after establishing
local descriptions of the two weighted distributions by tests.

## Radial derivatives

For a set \(V\) of target indices, `orbitalPairs` is the complex span of
\[
  \left(\sum_i m_{ki}\operatorname{ev}^A_i,\operatorname{ev}^B_k\right)
\]
for the selected regular indices \(k\in V\). Let \(E\) be a real normed
vector space and let \(U\subseteq E\) have closure containing a neighborhood
of zero. Take distribution families \(a(x),b(x)\) on the respective test
quotients, smooth at zero after evaluation on any fixed test. Require that
for every \(V\in L'\), the pair \((a(x),b(x))\) lies in `orbitalPairs`
for \(V\) whenever \(x\in U\) is sufficiently close to zero. Thus the
regular description can exclude the singular parameter itself.

For each order \(n\) and tuple of directions \(d\) there is a
\(\delta\in D_B\) such that \(T^*\delta\in D_A\) and
\[
 \delta(g)=D^n_0[b(\cdot)(g)] (d),\qquad
 (T^*\delta)(f)=D^n_0[a(\cdot)(f)] (d).
\]
These are real Fréchet derivatives, complex linear in the test. Order zero
is included. The statement assumes smooth extensions for the two families.
It neither supplies the group-specific extensions nor asserts that their
derivatives exhaust all geometric distributions. For the weighted
comparison, existence of the local representatives is an additional input.
