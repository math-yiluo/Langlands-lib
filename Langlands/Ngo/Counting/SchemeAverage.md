# The finite component average for a scheme action

Let \(G\) be a commutative group scheme acting on a scheme \(X\), both
of finite type over a finite field \(k\). Write \(\sigma\) for geometric
Frobenius on coefficients. `geometricAction` evaluates the given
`SchemeAction` on the test scheme \(\operatorname{Spec}\bar k\).
`pointFrobenius` acts on \(X(\bar k)\) by coefficient change.
The lemma `geometricAction_frobenius` applies naturality of the action
to this change of coefficients, giving
\(\sigma(gx)=\sigma(g)\sigma(x)\).

`SchemeTwists` is the groupoid of \((x,p)\) satisfying \(p\sigma(x)=x\).
An arrow labelled by \(h\in G(\bar k)\) takes this pair to
\((hx,hp\sigma(h)^{-1})\). Write \(c:G(\bar k)\to B\) for the projection
modulo the geometric points of the neutral group \(G^0\).

`SchemeAverageStatement` asserts finiteness of \(B\), of the groupoid
in the sense of `GroupoidCardinality.IsFinite`, and of
\(X_p=\{x\in X(\bar k)\mid p\sigma(x)=x\}\) for each \(p\).
For any section \(s\) of \(c\) as a map of sets and any character
\(\kappa:B\to K^\times\) with \(\kappa c\sigma=\kappa c\) over a
characteristic zero field \(K\), the statement gives

\[
 |G^0(k)|\sum_{[(x,p)]}
 \frac{\kappa(c(p))}{|\operatorname{Aut}(x,p)|}
 = \frac{1}{|B|}\sum_{b\in B}\kappa(b)|X_{s(b)}|.
\]

This is the counting step for Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §8.1, pp. 136–138, especially 8.1.6. It specializes
the component average to a scheme action. For finiteness, the
Frobenius orbit of \(p\) is finite and the product over a period has
finite order. Iterating the point equation therefore places \(X_p\)
inside the fixed set of one positive power of Frobenius. The factor
on the left comes from the fixed kernel of \(c\) via `NeutralPoints`.
The statement allows Frobenius to permute components. It concerns the
twisted groupoid before comparisons with the quotient stack and with
compactly supported cohomology.
