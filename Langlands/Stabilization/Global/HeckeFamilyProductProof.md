# Proof of products of local compatible families

`heckeFamilyProduct` proves
[HeckeFamilyProductStatement](HeckeFamilyProduct.md), the step in the proof
of Arthur's Proposition 3.5.1 (*The Endoscopic Classification of
Representations*, §3.5, pp. 161–162) where compatible local families are
multiplied with the prescribed unramified factors outside a finite set
\(S\) of places. The argument uses only the definitions of
[HeckeFamilyProduct](HeckeFamilyProduct.md),
[PlaceTests](PlaceTests.md), [RestrictedHecke](RestrictedHecke.md) and
[CompatibleFamily](CompatibleFamily.md), the decomposition
`finiteSetDecomposition` of the adelic points at a finite set of places,
and `PlaceTestsStatement`, which is a hypothesis of the statement.

## Coordinates

Three lemmas about coordinates are proved first.

* `atPlace_awayPart_self` and `atPlace_awayPart_of_ne`: the point
  `awayPart v x` has the identity at \(v\) and the components of \(x\) at
  every other place. This follows from `atPlace_ofPlace_same` and
  `atPlace_ofPlace_of_ne`.
* `outsideValue_congr`: if \(x\) and \(y\) have the same components at the
  finite places outside a finite set \(T\), then
  `outsideValue K T x = outsideValue K T y`. Indeed the predicate
  `OutsideShift K T x z` depends on \(x\) only through the components of
  \(x z^{-1}\) at the finite places outside \(T\), so the two predicates
  are equal as functions of \(z\). The outside values, defined from the
  same existence statement and the same chosen \(z\), then agree.

## One product (first conclusion)

Fix `M : D.ProductAt τ S` and local tests \(f_v\), \(v \in S\). Let
\(h_0\) be the symmetric test given by `M.unit`, which equals the outside
value on the subgroup `awayKernel F G S` of points trivial at \(S\).

`exists_partial` replaces the coordinates one at a time. For every finite
set \(T\) of places of \(S\) it produces a symmetric test \(g_T\) with
\[
  g_T(x) = \Bigl(\prod_{v \in T} f_v(x_v)\Bigr)\, h_0(y)
\]
whenever \(y\) agrees with \(x\) at every place outside \(T\) and is the
identity at every place of \(T\). The proof is by induction on \(T\). For
\(T = \varnothing\) the conditions force \(y = x\) (`ext_atPlace`), and
\(g_\varnothing = h_0\). To add a place \(v \notin T\), let \(k\) be the
slice \(y \mapsto g_T(\mathrm{ofPlace}_v(1)\, y)\) of \(g_T\) at the
identity of \(v\). It belongs to `awayTests` by definition. Put
\(g_{T \cup \{v\}} = \) `prodAt` \(f_v\, k\), which is symmetric by
`M.split v`. Its value at \(x\) is \(f_v(x_v)\, g_T(\mathrm{awayPart}_v
x)\). The point `awayPart v x` agrees with \(x\) away from \(v\) and is
the identity at \(v\). So the inductive hypothesis applies to it and to
the same \(y\), and the factors \(f_u\), \(u \in T\), are unchanged because
\(u \ne v\).

`existsUnique_represents` takes \(T = S\) and, for each \(x\), the point
\(y\) obtained by clearing the coordinates of \(x\) at \(S\), the second
component of `(finiteSetDecomposition F G S).symm x`. This \(y\) lies in
`awayKernel F G S` and agrees with \(x\) outside \(S\), so
\(h_0(y)\) is the outside value of \(y\), which equals the outside value of
\(x\) by `outsideValue_congr`. Hence \(g = g_S\) satisfies
`g.val = M.tensor f`.

For the decomposition at a place \(v \in S\), let \(k\) be the function on
`awayKernel F G {v}` given by the product of the \(f_u(y_u)\), \(u \ne v\),
times the outside value of \(y\). Since `awayPart v x` has the components
of \(x\) away from \(v\), and \(v\) is not a finite place outside \(S\),
`multiplyAt v f_v k` equals `M.tensor f` (`Finset.mul_prod_erase`). If
\(f_v = 0\), then `M.tensor f = 0` and \(g\) is `prodAt` of \(f_v\) and
the zero away test. Otherwise `multiplyAt v f_v k` is the symmetric test
\(g\), and the second part of `PlaceTestsStatement` shows that \(k\) lies
in `awayTests`. Then \(g\) is `prodAt` of \(f_v\) and \(k\). So
`M.Represents f g` holds. Uniqueness is immediate: any representative has
value `M.tensor f`, and symmetric tests are determined by their values.

## Assembly (second conclusion)

Let `B : A.ProductData τ S U` satisfy `B.Factors`, and let the target
tests \(g_{v,e}\) satisfy `B.Local v (g v)` at every \(v \in S\). Choose for
each \(v\) a common source \(f_v\) with `(B.row v e).transfer f_v =
(B.row v e).stable (g v e)` for all \(e \in U\). By the first conclusion
take the representative \(s\) of the source product for `B.source` and,
for each \(e \in U\), the representative \(t_e\) of the target product for
`B.target e`. Define \(Y_e = t_e\) for \(e \in U\) and \(Y_e = 0\)
otherwise. The support of \(Y\) lies in the finite set \(U\).

The source \(s\), viewed in `D.space`, matches \(Y\).

* For \(e \notin U\) both sides vanish: the transfer by `Factors.inactive`
  and the stable image because \(Y_e = 0\).
* For \(e \in U\) and a regular index \(j\), `Factors.source` and
  `Factors.target` write the transfer of \(s\) and the stable image of
  \(t_e\) as the common weight times the product over \(S\) of the local
  transfer, respectively stable, rows times the limits \(b\) and \(c\) of
  the outside products of `sourceUnit` and `targetUnit`. By
  `Factors.units` the two outside families are the same function on the
  finite places outside \(S\), so `HasProd.unique` gives \(b = c\). The
  local factors agree by the choice of the common sources.

So \(Y\) is a compatible family. It satisfies `Assembles` by construction.
If \(Y'\) is another such family, its members vanish off \(U\), and for
\(e \in U\) its member represents the same product for `B.target e`, so it
equals \(t_e\) by the uniqueness in the first conclusion. Hence \(Y' = Y\)
by extensionality. The hypothesis that \(S\) contains the infinite places
is not used.
