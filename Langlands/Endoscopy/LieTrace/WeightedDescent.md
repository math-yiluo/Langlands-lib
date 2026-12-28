# Howe finiteness with errors under conjugation

Let \(G\) be a connected reductive group over a nonarchimedean local field
of characteristic zero. Take any family \(D_i\) of complex linear forms on
Schwartz–Bruhat tests on \(\mathfrak g(F)\). The index set may be infinite.
`WeightedDescentStatement` gives `HoweFinite D` under two hypotheses.

* `CompactModuloAction` gives a compact \(K\) such that every \(D_i\) vanishes
  on tests vanishing everywhere on \(\operatorname{Ad}(G(F))K\).
* `FiniteActionErrors` bounds the vectors
  \((D_i(f)-D_i(f'))_i\), where \(f'(\operatorname{Ad}(g)x)=f(x)\).
  For each compact open additive subgroup \(L\), one finite-dimensional
  subspace of \(\mathbb C^I\) contains these vectors for **all** \(g\in G(F)\)
  and all \(L\)-invariant \(f\). There is no period requirement on \(f'\).

The conclusion says that for every open additive subgroup, the restrictions
of the \(D_i\) to the tests invariant by that subgroup span a finite-dimensional
space. The hypothesis on differences is compatible with exact invariance by
taking the zero subspace.

This criterion isolates the descent argument for Waldspurger,
*Une formule des traces locale pour les algèbres de Lie p-adiques* (1995),
IV.1–IV.6, pp. 54–59. In particular, IV.5, p. 59, between (3) and (4),
uses III.3(f) and the vanishing of terms for proper parabolics. Here the
analogue is to perform the coset identities modulo a finite-dimensional
space containing the conjugation errors for the refined period. Enlarging
the period in the identity (3) preserves the source period condition.
The criterion is derived from this argument. Its application to weighted
orbital integrals requires separate proofs of support and of the error bound
using lower Levi subgroups.
