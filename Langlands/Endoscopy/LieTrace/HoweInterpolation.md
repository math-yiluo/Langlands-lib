# Reconstruction from finitely many rows

Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), IV.7, p. 59, interpolates the weighted orbital integrals
on a set of elements conjugate into a common compact subset of the Levi
Lie algebra. `HoweInterpolationStatement` isolates the linear algebra of
that corollary. The geometric hypotheses enter through `HoweFinite D`.

Let \(D_i\) be a family of complex linear forms on Schwartz–Bruhat tests
and let \(L\) be an open additive subgroup. Suppose that for each such
subgroup the restrictions to tests of that period span a finite-dimensional
space. Then there are finitely many distinct indices \(a_j\) in the original
family and tests \(b_j\) of period \(L\) such that
\[
  D_{a_j}(b_k)=\delta_{jk},\qquad
  D_i(f)=\sum_j D_{a_j}(f)\,D_i(b_j)
\]
for all \(i\) and all tests \(f\) of period \(L\). A zero span allows the
empty index set. One can impose the first equality by choosing the selected
rows as a basis and realizing its coordinate functionals by tests. This
also explains why compactness of the period subgroup in IV.7 is unnecessary
once the finite-dimensionality hypothesis is available.
