# Normalizing an opposite simple root vector

`Langlands.Ngo.principalRootBracket` proves `PrincipalRootBracketStatement`.
Let \(G\) be affine over a field \(k\) with \(2\ne 0\), with split pinning
\(p\) and torus inclusion \(i:T\to G\). For a simple root \(a\), write
\(e_a\) for the pinned vector and \(H_a=d(i\circ a^\vee)(1)\) for the
coroot tangent in \(\operatorname{Lie}(G)\). We construct a vector \(y_a\)
of weight \(-a\) satisfying \([e_a,y_a]=H_a\).

## Computing the bracket

`SplitPinning.hasRootRankOneRelations` gives linked maps
\(x_+,x_-:\mathbb G_a\to G\) over \(k\). Write \(X,Y\) for their tangents
at zero applied to \(1\). By `LinkedRoots.tangent_mem` these have weights
\(a,-a\), respectively. Indeed, for a torus point over any test algebra,
equivariance takes conjugation of the root point at a dual variable to
multiplication of that variable by the character value. This is exactly
the scalar action on the tangent vector.

Take \(A=k[\varepsilon]/(\varepsilon^2)\) and use the second dual variable
\(\delta\) over \(A\), with \(\delta^2=0\). The unit
\(u=1+\varepsilon\delta\) fixes both \(\varepsilon\) and \(\delta\) by
multiplication. Hence the rescalings by \(u^{-1}\) in the rank-one
relation disappear. Cancelling the final positive root factor gives
the identity of `LinkedRoots.conjugation`
\[
 x_+(\varepsilon)x_-(\delta)x_+(\varepsilon)^{-1}
 =x_-(\delta)\,(i\circ a^\vee)(1+\varepsilon\delta).
\]

Read this identity in the kernel of reduction modulo \(\delta\), where
the group law is tangent addition. `LinkedRoots.scaled_unit` identifies
\(1+\varepsilon\delta\) with the standard multiplicative tangent extended
to \(A\) and scaled by \(\varepsilon\). Thus `LinkedRoots.bracket_eq`
obtains
\[
 \operatorname{Ad}(x_+(\varepsilon))Y_A=Y_A+\varepsilon (H_a)_A.
\]
The group is smooth by reductivity, hence locally of finite type.
`LinkedRoots.bracket_of_adjoint` uses finite coordinates to take the
\(\varepsilon\)-coefficient of this equation. The adjoint differential
computes \([X,Y]\) in the ambient Lie algebra, so \([X,Y]=H_a\).

## Matching the pinning

The pinning trivializes the positive root space, giving \(X=c e_a\)
for some \(c\in k\). Choose \(y_a=cY\). This preserves the opposite
weight and bilinearity gives
\[
 [e_a,cY]=[c e_a,Y]=H_a.
\]
This argument uses no division and does not need the hypothesis on \(2\).

## Origin

This normalization is a derived step in constructing the principal triple
attached to a pinning in Ngô Bảo Châu, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.2 p. 9, with the
standing characteristic assumptions in §1.1 p. 8
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The calculation above derives the individual bracket directly from the
group scheme relation in `Langlands.GroupScheme.Reductive.SplitRootRankOneRelations`.
