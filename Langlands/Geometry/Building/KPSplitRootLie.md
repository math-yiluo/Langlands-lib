# Testing a toral and root expansion in a translated apartment

Let \(P\) be a parahoric building datum over a nonarchimedean local field
\(F\). Write \(\nu\) for `algebraicExtensionAddValuation F F`, normalized
to give a uniformizer value one. For an apartment point \(x\), a relative
root \(\alpha\), an additive parametrization \(u\) and a real number \(b\),
`ParahoricBuildingData.IsRootCoordinateAt` requires that \(u\) be
equivariant of weight \(\alpha\) for the apartment torus, represent the
root subgroup, and satisfy
\[
    x_\alpha(u(w))=\nu(w)+b\qquad(w\in F).
\]
Here \(x_\alpha\) denotes the root value function of \(x\). The condition
packages the representation and equivariance hypotheses of
`rootLieParametrization_mem_iff` with the additive constant in the
split root value formula of `SplitRootLineValue`. It specifies both the
coordinate and the constant. Existence for prescribed coordinates and
constants is a separate question.

`mem_lieFiltrationReal_adjoint_iff_split` assumes the centralizer model,
affine root group model and minimal congruent order statements, the
apartment axioms and absence of doubled relative roots. Conjugation by
\(g\) must carry the given maximal torus \(T\) onto the apartment torus
via the specified isomorphism. Take a finite family of parametrizations
\(u_j\) whose conjugates satisfy `IsRootCoordinateAt` at the same \(x\)
with distinct roots \(\alpha_j\) and constants \(b_j\). Write \(i\) for
the inclusion of \(T\). For any \(r\in\mathbb R\), toral tangent \(X\),
arbitrary \(z_j\in F\) and \(c_j\in F^\times\) of order zero, the theorem tests
membership of
\[
   \operatorname{Ad}(g)\left(di(X)+\sum_j z_j c_j\,du_j(1)\right)
\]
in the depth \(r\) Lie lattice at \(x\). The equivalent conditions are
\(\nu(d\chi(X))\ge r\) for every character \(\chi\) of \(T\) and
\(\nu(z_j)\ge r-b_j\) for every \(j\). The tangent denoted by \(1\) is
the standard dual number tangent of the additive group.

The proof commutes the differential with conjugation by
`adjoint_rootLieParametrization`. Equivariance puts each differential
in the required weight space by `rootLieParametrization_mem_weightSpace`.
Factoring the conjugated torus inclusion through the apartment torus
puts its differential in weight zero by `Lie.zeroWeightMap`. Thus
`mem_lieFiltrationReal_iff_components` separates all the terms after
multiplying by \(\pi^n\), where \(\pi\) is `LatticeTree.uniformizerInt`
and \(n\) is `indexShift r`.

The torus test is `mem_centralizerLieImage_adjoint_iff`.
For the roots, `mem_rootLie_adjoint_iff` applies
`rootLieParametrization_mem_iff` at the nonnegative depth \(r+n\).
Representation supplies membership in the root group. The remaining
inequality is \(r+n\le n+\nu(z_j)+b_j\), since the factors \(c_j\) have
valuation zero. Cancelling finite summands in `WithTop ℝ` also treats
zero coefficients. The common shift permits arbitrary negative depths.
