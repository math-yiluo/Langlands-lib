# Automorphy under the left-increment action of the Levi centre

The module `Langlands.Global.AdelicLeviCentreLeftAutomorphy` treats a group \(G\) and a
subgroup \(M\) with a homomorphism \(j : M \to G\), both with smooth infinite points.
\(Z\) denotes the centre of the enveloping algebra of \(M(F_\infty)\). For \(z \in Z\),
the relation `HasLeviCentreLeftAction` says that, at every \(x\), the function
\(m \mapsto \varphi(j(m)x)\) on \(M(F_\infty)\) is smooth and \(d\varphi(x)\) is the
value at \(1\) of \(z\) applied to it.

## Statements

`HasLeviCentreLeftAction.eq_adelicSliceOperatorValue`. If \(\varphi\) is smooth on
\(G(\mathbb A)\) (`IsAdelicSmoothFunction`), then \(d\varphi\) is the evaluation of the
left-increment operator `plotSmoothLeftIncrementAction` of \(z\) on the infinite slices
of \(\varphi\) (`adelicSliceOperatorValue`).

`HasLeviCentreLeftAction.rightEnveloping_on_slice`. Let \(M\) be connected reductive,
\(x \in G(\mathbb A)\) and \(m \in M(\mathbb A)\). Let \(b\) be the pushforward of \(z\)
to the enveloping algebra of \(G\), conjugated by the inverse of the infinite part of
\(x\) (`adelicEnvelopingConjugation`, `pointEnvelopingMap`). Then
\(d\varphi(j(m)x)\) equals the right derivative of \(\varphi\) by \(b\) at \(j(m)x\).
The element \(b\) depends on \(x\) only, not on \(m\).

`adelicSliceOperatorValue_translatedLeviRestriction`. For smooth \(\varphi\) on
\(G(\mathbb A)\), a point \(x\), and an element \(a\) of the enveloping algebra of \(M\),
the right derivative by \(a\) of the translated restriction
\(m \mapsto \varphi(j(m)x)\) is, at \(m\), the right derivative of \(\varphi\) at
\(j(m)x\) by the pushforward of \(a\) conjugated by the inverse of the infinite part of
\(x\).

`IsAutomorphicFunctionOn.leviCentreLeftAction`. Let \(G\) be connected reductive and
let \(M = M_J\) be the Levi of a standard parabolic \(Q_J\) of a standard parabolic
family. Let \(K\) be a maximal compact subgroup of \(G(\mathbb A)\) in Iwasawa
position for \(Q_J\), and let \(\rho\) be a closed matrix embedding. Let \(\varphi\) be an
automorphic function on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\) for the
infinite part of \(K\) and growth measured by \(\rho\) (`IsAutomorphicFunctionOn`). If
\(d\varphi\) is obtained from \(\varphi\) by the left increment of \(z\) along
\(M_J(F_\infty) \to G(\mathbb A)\), then \(d\varphi\) is automorphic in the same sense.

## Proof

The first statement identifies the slice of \(\varphi\) through \(x\) with the
pullback along \(j\) of the right translate of the slice through the finite part of
\(x\). The second compares the Levi differential with the ambient differential through
`plotSmoothPullback_envelopingAction` and moves the translation across the derivative
with `plotSmoothRightTranslation_envelopingAction`. The third is the same computation
for an arbitrary Levi enveloping element.

For automorphy, \(d\varphi\) is the slice operator value of the left-increment operator.
It therefore keeps smoothness and the open finite level
(`isAdelicSmoothFunction_adelicSliceOperatorValue`). It keeps finite type under the
infinite part of \(K\), because the operator commutes with right translation, and the
cofinite annihilator in the centre of the ambient enveloping algebra, because it
commutes with that centre (`plotSmoothLeftIncrementAction_commute`). Invariance under
\(U_J(\mathbb A)\) follows because the Levi normalizes the unipotent radical
(`ParabolicSliceAutomorphy.exists_levi_mul_radical_eq`). Invariance under \(M_J(F)\)
follows from `HasLeviCentreLeftAction.levi_mul`. The two invariances combine by
`isLeftInvariantUnder_sup`.

For moderate growth, write a point as \(u\,m\,k\) with \(u \in U_J(\mathbb A)\),
\(m \in M_J(\mathbb A)\) and \(k \in K\)
(`ParabolicSliceAutomorphy.exists_radical_levi_compact`). Unipotent invariance and the
second statement give the value of \(d\varphi\) at \(umk\) as a right derivative of
\(\varphi\) by an element fixed by \(k\). Expand that element as
\(\sum_i c_i(k^{-1}) u_i\) (`adelicEnvelopingConjugation_expansion`). The continuous
coefficients are bounded on the compact group \(K\), and each \(u_i\) satisfies the
uniform moderate growth bound of \(\varphi\) (`automorphicFunctionUniformGrowth`).
When the matrix size is \(0\), the adelic group is a point and the bound is immediate.
