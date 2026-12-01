# Tangent coefficients in a split Weil presentation

The tangent vectors of the multiplicative Weil restriction
\(\operatorname{Res}_{B/A}\mathbf G_m\) (`WeilGm.groupScheme`) over a base
\(A\) are the dual-number points \(1+\varepsilon b\), and
`WeilGm.lieCoefficientEquiv A B` records their coefficient \(b\in B\).
The tangent vectors of the split torus \(\mathbf G_m^I\) are the
infinitesimal points `splitTorus.infinitesimalLinear I A v` with
coordinates \(v\in A^I\). This module compares the two under the
splitting isomorphisms of `Langlands.GroupScheme.Torus.WeilRestrictionSplit`
and `Langlands.GroupScheme.Torus.WeilRestrictionDecomposition`.

## The split case

`WeilGm.lieKernelLinearEquiv_splitIso` states: for a field \(k\) and a
finite index type \(I\), the isomorphism `WeilGm.splitIso` from
\(\operatorname{Res}_{k^I/k}\mathbf G_m\) to \(\mathbf G_m^I\) sends a
tangent vector with coefficient \(b\in k^I\) to the infinitesimal point
with coordinates \(b\).

On affine test algebras \(R\), the private lemma
`splitIso_hom_affinePoints_val` shows that the split isomorphism applies
the product tensor equivalence `piTensorEquiv` \(:k^I\otimes_k R\simeq R^I\)
to the affine unit of a point. For \(R=k[\varepsilon]\), the private lemma
`piTensorEquiv_dualNumber` shows that this equivalence evaluates both
dual-number coefficients at each index. The tangent unit has constant
coefficient \(1\) and \(\varepsilon\)-coefficient
`WeilGm.lieCoefficientEquiv` (`WeilGm.dualUnitsEquiv_lieCoefficientEquiv`).

## After scalar extension

`WeilGm.decompositionIso_lie_baseChange` treats a commutative ring \(A\), a
finite projective \(A\)-algebra \(B\), an \(A\)-algebra \(K\) that is a
field and an algebra decomposition \(e:K\otimes_A B\simeq K^I\). For a
tangent vector \(X\) of \(\operatorname{Res}_{B/A}\mathbf G_m\) with
coefficient \(b\), extend \(X\) to \(K\) (`lieKernelMapLinear` along
\(A\to K\), followed by the inverse of `Lie.kernelBaseChangeLinearEquiv`)
and apply the splitting `WeilGm.decompositionIso` of the base change. The
result is the infinitesimal point of \(\mathbf G_m^I\) over \(K\) with
coordinates \(e(1\otimes b)\). The proof writes `decompositionIso` as
`algebraBaseChangeIso`, then `congrIso e`, then `splitIso`, and composes
`WeilGm.lieCoefficientEquiv_baseChange` with the split case.

## Source

This is the dual-number form of the comparison of Weil points with split
coordinates used for induced tori in the proof of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition B.6.9, printed
pp. 673–674 (PDF pp. 704–705), where the Lie algebra of
\(\operatorname{Res}_{\ell/k}S\) is computed through that of the split
torus \(S\) over \(\ell\). Literature ID
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
