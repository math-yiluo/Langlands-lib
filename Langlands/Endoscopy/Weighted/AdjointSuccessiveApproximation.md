# Successive approximation by a dynamic unipotent subgroup

Module `Langlands.Endoscopy.Weighted.AdjointSuccessiveApproximation`.

## Setting

Let \(k\) be a field, \(\varphi : H \to G\) a homomorphism of affine group schemes over \(k\)
with \(G\) locally of finite type, and \(\chi : \mathbb G_m \to H\) a cocharacter. Write
\(\mathfrak g(w)\) for the weight space of weight \(w\) of \(\chi \circ \varphi\) in
\(\operatorname{Lie}(G)(k)\) (`weightSpace (χ ≫ φ) (Gm.powerHom _ w)`),
\(\mathfrak g(\ge n) = \bigoplus_{w \ge n} \mathfrak g(w)\) (`weightAtLeast (χ ≫ φ) n`),
\(\mathfrak h(j)\) for the weight spaces of \(\chi\) in \(\operatorname{Lie}(H)(k)\), and
\(U = U_H(\chi)(k)\) for the rational points of `Dynamic.unipotent χ`. The action
\(g \cdot Y\) of a rational point of \(G\) is the adjoint action `RationalLie.rationalAdjoint`,
and \(d\varphi\) is `Lie.targetMapLinear φ k`.

## Auxiliary lemmas (namespace `GradedNilpotent.AdjointSuccessiveApproximation`)

- `weightSpace_le_weightAtLeast`: \(\mathfrak g(i) \le \mathfrak g(\ge n)\) for \(n \le i\).
- `weightAtLeast_le_of_le`: \(\mathfrak g(\ge n) \le \mathfrak g(\ge m)\) for \(m \le n\).
- `exists_weightAtLeast_eq_bot`: some \(\mathfrak g(\ge N)\) is zero. The weight spaces of
  the split torus \(\mathbb G_m\) form an internal direct sum
  (`isInternal_weightSpace_of_isSplitTorus`), so the family \(i \mapsto \mathfrak g(i)\) is
  independent (composed with the injectivity of \(i \mapsto (t \mapsto t^i)\),
  `Gm.powerHom_injective`). In the finite-dimensional space \(\operatorname{Lie}(G)(k)\) only
  finitely many members of an independent family are nonzero, so the set of weights with
  \(\mathfrak g(i) \ne 0\) is bounded above by some \(B\), and \(N = B + 1\) works.
- `smul_add_eq`: the adjoint action of a rational point is additive (it is the linear map
  `RationalLie.conjugation G g`).
- `smul_sub_mem_weightAtLeast`: if \(x \in \mathfrak g(j)\) and
  \(g \cdot Y - Y - [x, Y] \in \mathfrak g(\ge w + j + 1)\) for every \(Y \in \mathfrak g(w)\),
  then \(g \cdot D - D \in \mathfrak g(\ge m + j)\) for every \(D \in \mathfrak g(\ge m)\). The
  map \(D \mapsto g \cdot D - D\) is linear, so it suffices to check this on each
  \(\mathfrak g(w)\) with \(w \ge m\), where \(g \cdot Y - Y\) is the sum of
  \(g\cdot Y - Y - [x, Y] \in \mathfrak g(\ge w + j + 1)\) and
  \([x, Y] \in \mathfrak g(w + j)\) (`Lie.lie_mem_weightSpace_add`).

## Main theorem

`GradedNilpotent.exists_unipotent_smul_eq_of_bracket_surjective` assumes

- `hA1`: for \(u \in U\) and \(Y \in \mathfrak g(w)\),
  \(\varphi(u) \cdot Y - Y \in \mathfrak g(\ge w + 1)\);
- `hA2`: for \(j \ge 1\) and \(z \in \mathfrak h(j)\) there is \(u \in U\) with
  \(\varphi(u) \cdot Y - Y - [d\varphi(z), Y] \in \mathfrak g(\ge w + j + 1)\) for every
  \(w\) and \(Y \in \mathfrak g(w)\)

(these are the two clauses of `AdjointUnipotentExpansionStatement` for \(\varphi\) and
\(\chi\)); a subspace \(V\) stable under \(\varphi(U)\) (`hVad`) such that every
\(v \in V \cap \mathfrak g(\ge n)\) has some \(r \in V \cap \mathfrak g(n)\) with
\(v - r \in \mathfrak g(\ge n + 1)\) (`hVgr`); an element \(Y \in V \cap \mathfrak g(2)\) with
\(V \cap \mathfrak g(i + 2) \subseteq [d\varphi(\mathfrak h(i)), Y]\) for every \(i \ge 1\)
(`hsurj`); and \(X \in V\) with \(X - Y \in \mathfrak g(\ge 3)\). It concludes that
\(X = \varphi(u) \cdot Y\) for some \(u \in U\).

### Proof

By induction on \(n \in \mathbb N\) there is \(u \in U\) with
\(X - \varphi(u)\cdot Y \in \mathfrak g(\ge n + 3)\). For \(n = 0\) take \(u = 1\).

For the step, let \(Y' = \varphi(u)\cdot Y\), which lies in \(V\) by `hVad`. The error
\(X - Y'\) lies in \(V \cap \mathfrak g(\ge n + 3)\), so `hVgr` gives a leading term
\(r \in V \cap \mathfrak g(n + 3)\) with \(X - Y' - r \in \mathfrak g(\ge n + 4)\). By `hsurj`
with \(i = n + 1\) there is \(z \in \mathfrak h(n + 1)\) with \([d\varphi(z), Y] = r\), and
`hA2` gives \(u' \in U\) whose adjoint action is \(1 + \operatorname{ad} d\varphi(z)\) up to
weight \(n + 2\) more. With \(g = \varphi(u')\), the new error is
\[
X - g\cdot Y' = (X - Y' - r) - \bigl(g\cdot Y - Y - [d\varphi(z), Y]\bigr)
  - \bigl(g\cdot(Y' - Y) - (Y' - Y)\bigr),
\]
using \(g \cdot Y' = g\cdot Y + g\cdot(Y' - Y)\) (`smul_add_eq`). The first term lies in
\(\mathfrak g(\ge n + 4)\) by the choice of \(r\), the second by `hA2` applied to
\(Y \in \mathfrak g(2)\). For the third, \(Y' - Y \in \mathfrak g(\ge 3)\) by `hA1`, and
\(d\varphi(z) \in \mathfrak g(n + 1)\) (`targetMapLinear_mem_weightSpace`), so
`smul_sub_mem_weightAtLeast` puts it in \(\mathfrak g(\ge 3 + (n + 1))\). Hence \(u'u\) works
for \(n + 1\), since \(\varphi(u'u) = \varphi(u')\varphi(u)\).

Finally take \(N\) with \(\mathfrak g(\ge N) = 0\) (`exists_weightAtLeast_eq_bot`) and apply
the induction with \(n = \max(N, 0)\): then \(X - \varphi(u)\cdot Y\) lies in
\(\mathfrak g(\ge n + 3) \le \mathfrak g(\ge N) = 0\).

The proof uses no hypothesis on the field, on \(H\) beyond affineness, or on the
characteristic: all the group-theoretic input is in `hA1` and `hA2`.
