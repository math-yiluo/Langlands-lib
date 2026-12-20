# Twisted maps of signed cut diagrams

Internal construction for the twisted Aubert complex of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504), Appendix B, §B.4, which follows Cheng–Kaletha, *The Aubert and Bernstein
involutions for disconnected groups*, §2.7. Here everything is linear algebra over the signed
cut diagrams `CutComplex.Diagram` of [SignedCutComplex](../SignedCutComplex.md).

A cut diagram `D` assigns a complex vector space `D.Obj s` to each finite set `s` of removed
roots and a linear map `D.map` to each inclusion. For a bijection `a` of the roots,
`DiagramTwist D E a` consists of linear maps `obj s : D.Obj s → E.Obj (a s)` with
`obj t ∘ D.map (s ⊆ t) = E.map (a s ⊆ a t) ∘ obj s`. In the source these are the maps
\(X_J(\theta)\colon X_J(\pi)\to X_{\theta(J)}(\pi)\), indexed by the complement \(s=S\setminus J\).

Since `a s` and a set equal to it need not be definitionally equal, `app h` composes `obj s`
with `E.map` along `h : a s = t`. `app_natural` is the naturality square for arbitrary such
identifications, and `app_congr` changes the source index along an equality.

## The signed map

`total` sends a family `x` to the family whose value at `t` is
\[
 \lambda_{a^{-1}t}(a)\cdot \mathrm{app}\bigl(x(a^{-1}t)\bigr),
\]
where \(\lambda_s(a)\) is `orientationSign a s` of [Orientation](Orientation.md). This is the
tensor product \(X_J(\theta)\otimes\lambda_J(\theta)\) of the source in the coordinates of
the decreasing top wedge.

`total_step` shows that it carries the signed insertion `D.step i` to `E.step (a i)`. At a
target `t` with `a i ∈ t`, the set \(a^{-1}t\) contains `i`, and \(a^{-1}(t\setminus\{a i\})\) is
\(a^{-1}t\setminus\{i\}\). Naturality moves the twist past the transition map, and the
remaining scalar identity
\(\lambda_s(a)c_s(i)=c_{as}(a i)\lambda_{s\setminus\{i\}}(a)\) is `orientationSign_mul_sign`.
Summing over `i` and reindexing by `a` gives `total_differential`: the signed map commutes
with the alternating differential.

## Degrees

The bijection `a` preserves cardinality, so `degree k` restricts `total` to the homogeneous
degree `k`. `degree_apply` gives its component formula, `extend_degree` identifies it with
`total` on families extended by zero, and `degree_differential` is the chain-map law for
`degreeDifferential`.

`total_mapTotal` and `degree_mapDegree` say that the signed maps commute with termwise maps
`f`, `f'` when `f'` commutes with the transitions of the target diagrams and
`f' ∘ T.obj = T'.obj ∘ f` on each term.

`degree_degree` is the involution law. If `a` is an involution and `S.app ∘ T.app` is the
identity on every term, then the signed degree maps of `T` and `S` are mutually inverse. The
orientation factors cancel by `orientationSign_square`.
