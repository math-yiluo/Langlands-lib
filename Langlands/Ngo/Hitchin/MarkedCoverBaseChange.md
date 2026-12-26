# Detection on a marked cover after base change

Keep the field $k$, connected proper $X/k$, proper flat $q : Y\to X$
with $Y$ reduced and nonempty marking $z : Z\to X$ of
`MarkedCoverFunctions`. Assume in addition that $z$ is proper. A rational
point satisfies this condition since $X$ is separated over $k$.

For any scheme $T$ over $k$, let $X'$, $Y'$, $Z'$ be the base changes and
$q'$, $z'$ the induced maps to $X'$. `MarkedCover.testEmbedding` embeds
$\Gamma(Y',\mathcal O)$ in $\Gamma(Y'\times_{X'}Z',\mathcal O)$ by the
first projection. The diagrams identifying the three base changes can be
any Cartesian squares. The test scheme can have nilpotents.

The argument applies more generally to a map $i$ between proper $k$-schemes
for which pullback of global functions is injective. On $T=\operatorname{Spec} S$,
`affine_injective` uses `FieldGlobalFunctions.baseChangeAlgebraEquiv` on
both schemes. The pullback of functions on the test is identified with the
tensor product of $i^*$ with $S$ by checking the scalar times pullback
formula on pure tensors and using additivity. Tensoring preserves injectivity
over a field. For `baseChange_injective`, pull back the affine open cover of
$T$ and use equality of sections on each member. Finally the square for the
marked fibre projection is Cartesian by pullback pasting and cancellation,
so `MarkedCover.injective` over $k$ gives the embedding on $T$.

This extends the function argument for the marking in Ngô, *Le lemme
fondamental pour les algèbres de Lie* (2010), §4.5.6 and Proposition 4.5.7,
pp. 62–63, to all tests of a fixed cover over a field. A cover varying
with the Hitchin parameter would require a relative argument.
