# Compact support descent to geometric invariants

`Langlands.Ngo.Counting.coverDescent` proves `CoverDescentStatement`.
For a finite étale surjection \(r:Y\to X\) of finite type schemes over the
finite field \(k\), let \(\Gamma\) act on \(Y_{\bar k}\) over \(X_{\bar k}\)
by the geometric covering transformations in the statement. In each degree
\(n\), the given pullback \(r^*\) is injective and
\[
  \operatorname{im}(r^*) = D.H(Y,n)^\Gamma.
\]
The compact support groups, their pullbacks, the separated comparison and
the compatible localization sequences are inputs to this deduction.

## Separated schemes

For every base, `fixed` applies `T.equivariant` to a deck transformation
and the identity on the base. Since `D.pull_refl` identifies the latter
pullback with the identity, every class in the image is fixed.

If \(X\) is separated over \(k\), so is \(Y\) by finiteness of \(r\).
Geometric base change preserves the finite étale surjection. Apply
`EtaleTransfer.compactDescent` to the resulting cover over \(\bar k\).
The linear equivalences \(e\) on the base and \(d\) on the cover supplied
by `T.AgreesOnSeparated` satisfy
\(d(r^*x)=\bar r^*(e(x))\). Injectivity of \(\bar r^*\) therefore gives
injectivity of \(r^*\). For a fixed class \(v\), equivariance of \(d\)
makes \(d(v)\) fixed as well. If \(\bar r^*z=d(v)\), then \(e^{-1}z\)
is a preimage of \(v\).

## Restricting the geometric action

`restrictAction` works for any pullback \(V=Y\times_X U\) with projections
\(p:V\to Y\) and \(s:V\to U\). Lift \((\rho_a\circ p,s)\) to an endomorphism
\(\sigma_a\) of \(V\). The two projections determine every map to \(V\), so
\(\sigma_b\circ\sigma_a=\sigma_{ab}\). The original \(\rho_1\) is an
idempotent automorphism, hence the identity by cancellation. Thus
\(\sigma_1\) is the identity and \(\sigma_{a^{-1}}\) inverts \(\sigma_a\).

To verify `ProEtale.IsGaloisAction`, take maps \(x,y:T\to V\) with
\(sx=sy\). Apply the original condition to \(px,py\). On the open indexed
by \(a\) it gives \(py=\rho_a px=p\sigma_a x\). There also
\(sy=s\sigma_a x\), so the same opens witness \(y=\sigma_a x\) locally.
Here the forgetful functor from schemes over the base preserves the
pullback, allowing arbitrary test schemes \(T\).

## Localization

`DescentAt T X` quantifies over all covers and actions over \(X\).
The proof applies `equivariantInduction` with the trivial smooth group
scheme and a predicate independent of its action. This leaves the finite
group of geometric covering transformations arbitrary.

For the separated open \(U\) and its reduced closed complement \(Z\), form
\(V=Y\times_X U\) and \(W=Y\times_X Z\). Both induced covers are finite
étale surjections. In particular \(V\) is separated over \(k\), and \(W\)
is reduced by `SmoothReducedBase.isReduced_of_smooth_of_isReduced` applied
to the étale map to \(Z\). Geometric base change preserves both squares,
so the preceding construction gives compatible geometric actions on the
two covers.

`D.pull_trans` turns \(\rho_{ab}=\rho_b\circ\rho_a\) into the product law
\(\rho_{ab}^*=\rho_a^*\rho_b^*\) for the linear actions in each degree.
`T.HasLocalization` supplies the long exact rows for \((U,X,Z)\) and
\((V,Y,W)\), the commuting pullback maps between them and equivariance of
the upper row, including the connecting maps. The two outside maps identify
their sources with the invariants by descent on \(U\) and \(Z\). Since
`fixed` gives pointwise invariance of the middle image,
`Langlands.LinearAlgebra.invariantsLocalization` over the characteristic
zero field `PadicAlgCl ℓ` gives the same identification in the middle.
