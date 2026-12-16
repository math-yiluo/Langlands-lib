# The twisted discriminant modulo the toral Lie algebra

`Langlands.Endoscopy.Real.realEllipticDiscriminant` proves
[`RealEllipticDiscriminantStatement`](RealEllipticDiscriminantStatement.md).
For every \(m\geq 0\) and \(a\in(\mathbb C^\times)^{m+1}\), the twisted
rotation \(A(a)\) preserves the skew Lie algebra \(\mathfrak g\) and its
full diagonal subspace \(\mathfrak t\) under conjugation. The determinant is
\[
 \det(1-\operatorname{Ad}(A(a))\mid \mathfrak g/\mathfrak t)
   = D(a)D(a^{-1}),
\]
where \(D\) is `EllipticDenominator.product`. The inverse is taken
coordinatewise. The calculation needs neither regularity nor unitarity.

## Conjugation in split coordinates

Write \(i^*\) for the opposite axis in the same plane and \(\sigma\) for
`exchange`, which interchanges the two distinguished axes and fixes the
others. Let \(w_a\) take the values \(a_k,a_k^{-1}\) on the left and right
axes of plane \(k\). The identity \(A(a)e_{\sigma j}=w_a(j)e_j\) gives
`entry_adjoint` by evaluating \(\operatorname{Ad}(A(a))(X)A(a)=A(a)X\)
on \(e_{\sigma j}\). Thus
\[
 (\operatorname{Ad}(A(a))X)_{ij}
     =\frac{w_a(i)}{w_a(j)}X_{\sigma i,\sigma j}.
\]
The multiplier is unchanged at \((j^*,i^*)\), since opposite weights are
reciprocal. As \(\sigma\) commutes with opposition, the skew relation
\(X_{ij}=-X_{j^*,i^*}\) is preserved. Distinct indices remain distinct
under \(\sigma\), so diagonal matrices remain diagonal. These are the two
parts of `stable`.

## Representatives for the quotient

Let \(\mathfrak u\) be `lower m`, the strictly lower triangular skew space.
The map `reversal` acts by \(R(X)_{ij}=X_{i^*,j^*}\). Opposite positions
sum to \(2m+1\), so \(R\) exchanges the two strict triangles. In contrast,
reflection \((i,j)\mapsto(j^*,i^*)\) preserves each triangle. Hence taking
the strictly lower triangular part \(L(X)\) of a skew matrix preserves
skewness (`lowerPart`).

The linear map `combine` sends \((X,Y)\in\mathfrak u\times\mathfrak u\)
to \(X+R(Y)\). It induces an isomorphism onto \(\mathfrak g/\mathfrak t\).
Indeed, equality modulo \(\mathfrak t\) gives equality of every off-diagonal
entry. The lower entries recover \(X\), and the upper entries recover
\(Y\) after reversal (`combine_injective`). For any \(Z\in\mathfrak g\),
the pair \((L(Z),L(R(Z)))\) gives a representative with the same
off-diagonal entries as \(Z\) (`combine_surjective`). This removes every
diagonal direction, including that of the distinguished plane.

## The two determinants

Put \(F_a=1-\operatorname{Ad}(A(a))\). Since
\(w_{a^{-1}}(i^*)=w_a(i)\) and \(\sigma(i^*)=(\sigma i)^*\), the entry
formula gives `combine_difference`, namely
\[
 F_a(X+R(Y))=F_a(X)+R(F_{a^{-1}}(Y)).
\]
[`realEllipticDenominator`](RealEllipticDenominatorProof.md) applied at
\(a\) and \(a^{-1}\) supplies stability of \(\mathfrak u\) in both cases
and computes the two restricted determinants. In `quotientDet_eq` the
quotient isomorphism conjugates the product map on the two copies of
\(\mathfrak u\) to the induced difference on the quotient.
`LinearMap.det_conj` and `LinearMap.det_prodMap` give the asserted product.
For \(m=0\) both products are empty and the determinant is one.

## Source context

The outer action is the even orthogonal case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[Appendix E.1, pp. 195–197](https://arxiv.org/abs/2410.13504v3)
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Kaletha–Mezo, [§6.10, proof of Lemma 6.10.2, pp. 75–76](https://arxiv.org/abs/2605.06922v1)
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`),
use the square root of the absolute value of the quotient determinant for
\(\Delta_{IV}^G\). The argument here computes the complex determinant
itself in the split elliptic chart. The other factors of the character
identity lie outside this calculation.
