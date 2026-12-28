# Principal lifts and Hecke characters of the base field

Let \(K\) be a number field and \(\psi\) a continuous character of its
idele class group with values in \(\mathbf C^\times\). For a quadratic
algebra of radicand \(d\in K\), `normUnit` is its algebra norm restricted
to units. The comparison in this module uses the composition of the
local components of \(\psi\) with the local quadratic norms.

## Finite support and the diagonal identity

For a quadratic unit \(x\), put \(g=N(x)\in K^\times\).
`heckeLocal` is the pullback at a finite place, where the algebra may
split. Evaluating on \(x\) gives `heckeFinite`. The identity
`norm_mapExtension` gives `normUnit_extend`, so `heckeFinite_apply`
identifies this value with the finite component of \(\psi\) on the
corresponding coordinate of the principal idele of \(g\).
`heckeInfinity` uses the infinite coordinates of that idele.

`heckePlaces` takes the union of `multiplicativeIntegralControl ψ`
and the finite places where this principal idele is a nonunit.
`hecke_diagonal` applies `diagonal_multiplicative_product` from
`Langlands.Global.Factors.HeckeMultiplicativeProductFormula` to any
finite superset. Comparing this identity for `heckePlaces` and for
its enlargement by a single place proves `heckeFinite_support`.
Thus the product over all finite places is well defined by finite
multiplicative support. Multiplication by the product of all infinite
components gives one (`hecke_full_product`).

## Selected real places

Let \(r\) embed a finite index set into the real places of \(K\).
In the coordinate of its \(i\)-th real embedding, `heckeReal` composes
the norm with the inverse real completion isomorphism and the
corresponding component of \(\psi\). `heckeReal_apply` checks this
coordinate change on \(x\). The norm is continuous by its polynomial
formula in the two coordinates. When \(d\) has nonsquare image at every
selected place, `auxiliaryCharacter_smooth_iff` therefore proves
`smoothHeckeReal`.

With this nonsquare hypothesis `heckeReal_character` evaluates the
comparison character on `principalPairs` using `auxiliaryMu_section`.
It gives the product of the selected real components at \(g\). Define
`heckeComplement` by
\[
 C_{\psi,r}(x)=
 \prod_{v\mid\infty,\ v\notin r(I)}\psi_v(g)
 \prod_{v\nmid\infty}\psi_v(g).
\]
Splitting the infinite product at the image of the injection gives
`hecke_product`,
\[
 C_{\psi,r}(x)\,
 \operatorname{character}(\texttt{heckeReal}\ \psi\ r\ d)
      (\texttt{principalPairs}\ r\ x)=1 .
\]
Unselected real places and all complex places contribute through the
complement. The identity concerns principal section lifts and characters
obtained from the base field by the norm.
