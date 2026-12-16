# The centre and the stabilizer of a Lie element

`Langlands.GroupScheme.Lie.adjointElementStabilizer` proves
`AdjointElementStabilizerStatement`. Let \(G\) be affine over a commutative
ring \(k\), and let \(b\) be an action on `vectorScheme G` with the given
adjoint formula on affine points. For any \(k\)-algebra \(K\) and Lie
element \(X\) over \(K\), write \(x\) for the corresponding scheme point.
The fibre of the stabilizer at \(x\) represents the centralizer of \(X\)
in \(G_K\).

Ngô defines the fibre \(I_x\) by the adjoint equation in §2.1, p. 29 of
*Le lemme fondamental pour les algèbres de Lie*, and uses the canonical
map from the centre to \(I_x\) in Corollary 2.3.2, p. 32
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The identification and triviality of the central action hold for every
\(X\). The corollary's assertion about connected components at regular
geometric points is a separate question.

## Central action

`center_le_adjoint_kernel` checks equality of morphisms on an affine open
cover of each test scheme after any restriction. On an affine test over
\(A\), surjectivity of `vectorPoints G A` writes the Lie point as a tangent
vector \(v\). By the hypothesis on \(b\) and `adjoint_val`, the central
point acts by conjugating \(v\) by its constant lift to the dual numbers
of \(A\). This lift is itself a restriction of the central point, so it
commutes with \(v\) and the conjugation fixes \(v\).

## Pulling back the universal stabilizer

For an action on a scheme \(Z\) over \(S\) and a point \(z:T\to Z\),
`fibre_points` starts with `stabilizerHom_represents` over \(Z\).
`IsRepresentedBy.baseChange` pulls this representation back along \(z\),
and `IsRepresentedBy.comp_iso` transports it along the comparison
\((G_Z)_T \simeq G_T\). The resulting homomorphism is `fibreInclusion`.
In particular its underlying morphism over \(T\) is a monomorphism.

On a test \(U\) over \(T\), the resulting range condition tests the inverse
image of the group point under this comparison. The lemma
`Descent.pullbackComparison_points` identifies its point over \(S\) with
the original one up to the canonical isomorphism of the two ways to view
\(U\) over \(S\). The tautological point of \(Z\) becomes the restriction of
\(z\) along the same isomorphism. Naturality of the action and cancellation
of the isomorphism give the condition that the group point fix this
restriction of \(z\).

## The fibre on affine tests

For a tower \(k\to K\to A\), apply this criterion to \(x\) on the test
\(\operatorname{Spec} A\). In `mem_adjointFibre_affine_iff`, precomposing both
sides with the inverse of `affineBaseTestIso` presents the test directly
over \(k\). The point \(g\) of \(G_K\) becomes the point \(g'\) of \(G\) given by
`affineBaseChangeEquiv`. By `vectorPoints_naturality`, the restricted Lie
point is the image of the coefficient extension \(X_A\) given by
`lieKernelMapLinear`. Applying the formula for \(b\) and injectivity of
`vectorPoints G A` gives precisely \(\operatorname{Ad}(g')X_A=X_A\).

Transport \(X\) through the inverse of `kernelBaseChangeEquiv` to obtain
\(Y\) in the Lie kernel of \(G_K\). The lemma
`mem_elementCentralizer_baseChange_affine_iff` gives the same equation
for membership in `elementCentralizer` of \(Y\). For an arbitrary
\(K\)-algebra \(A\), `affine_fibre_centralizer` takes its \(k\)-algebra
structure by composition.

## Representation on all tests

Given monicity from `fibre_points`, `elementCentralizer_isRepresentedBy_fibre`
proves equality of the two subgroup functors. A point in the range restricts
to a point in the range on every affine refinement. The affine comparison
then gives the commutation required in the definition of the centralizer
by taking the identity test there. Conversely, a point in the centralizer
fixes the restricted Lie point on each affine refinement. Naturality of
the action and of the base change equivalence identifies these equalities
with restrictions of the fixed-point equation on the original test.
Equality on an affine open cover implies that equation globally, giving
membership in the range.
