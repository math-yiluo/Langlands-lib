# Lang surjectivity by square-zero lifting

`Langlands.GroupScheme.GaloisPoint.commutativeLang` proves
[`CommutativeLangStatement`](CommutativeLang.md). For a connected commutative
group scheme \(G\) of finite type over \(k=\mathbf F_q\) and geometric Frobenius
\(\sigma\), every \(a\in G(\bar k)\) has the form \(h(\sigma h)^{-1}\).
The argument allows nonaffine and nonreduced groups. The finite type assumption
in the statement includes quasi-compactness, but the proof uses only local
finite type.

## The arithmetic Lang morphism

Write \(F_T\) for the \(q\)-power Frobenius of a \(k\)-scheme \(T\). This is a
morphism over \(k\) by `Scheme.Hom.absoluteFrobenius_comp`. By naturality, the
morphism \(L=F_G\cdot(\mathrm{id}_G)^{-1}\) acts on \(x\in G(T)\) by
\[
                  L(x)=(x\circ F_T)x^{-1}.
\]
This is `comp_lang`. Precomposition preserves products and the point groups
are commutative, so `Semidirect.isMonHom_of_mul_comp` makes \(L\) a group
homomorphism.

## Lifting without smoothness of the group

Let \(i:T_0=\operatorname{Spec}(C/I)\hookrightarrow T=\operatorname{Spec} C\)
with \(I^2=0\). The formula on affine schemes in `frob_spec` follows from
`Scheme.iterateFrobenius_Spec` and the expression of \(q\) as a power of the
characteristic. Since \(q\ge 2\), the ring map \(c\mapsto c^q\) kills \(I\).
Thus `frob_factor` gives \(r:T\to T_0\) with \(i\circ r=F_T\). Naturality and
monicity of \(i\) give \(r\circ i=F_{T_0}\).

Suppose \(x_0\in G(T_0)\) and \(y\in G(T)\) satisfy \(L(x_0)=y\circ i\).
The lift in `lift_lang` is
\[
                       x=y^{-1}(x_0\circ r).
\]
Indeed, \(x\circ i=L(x_0)^{-1}(x_0\circ F_{T_0})=x_0\). Consequently
\(x\circ F_T=x_0\circ r\), so \(L(x)=y\). In `lang_lifting` the map \(y\)
gives \(T\) its structure over \(k\), and the equation on \(T_0\) makes
\(x_0\) a morphism over \(k\) as well.

The composite of \(L\) with the structure morphism of \(G\) is that same
structure morphism. Cancellation gives local finite type for \(L\). Its
target is locally noetherian, so \(L\) is locally of finite presentation.
The [square-zero lifting criterion](../../AlgebraicGeometry/SquareZeroLiftingSmooth.md)
now gives smoothness of \(L\), hence flatness.

## Surjectivity and the Frobenius convention

By [`DynamicBaseConnected.irreducibleSpace_of_finiteType`](../Dynamic/BaseConnectedProof.md),
connectedness gives irreducibility of \(G\). Applying
[`DominantHomFlat.surjective_of_flat`](../DominantHomFlat.md) to the flat
homomorphism \(L\) proves surjectivity on the underlying space. The fibre at
\(a:\operatorname{Spec}\bar k\to G\) is therefore nonempty. It is locally of
finite type over \(\bar k\), hence Jacobson. In `geometric_lift` a closed point
of this fibre gives a \(\bar k\)-point by `pointOfClosedPoint`. Its projection
is a point \(b\in G(\bar k)\) with \(L(b)=a\).

Take \(h=b\circ F_{\operatorname{Spec}\bar k}\). The coefficient action in
`geometricFrobeniusOnPoints` precomposes with \(\operatorname{Spec}\sigma\).
On rings, \(\sigma(c^q)=\sigma(c)^q=c\) by
`FiniteField.geometricFrobenius_pow_card`. Thus `geometric_after_frob` gives
\(\sigma h=b\), and \(h(\sigma h)^{-1}=L(b)=a\).
