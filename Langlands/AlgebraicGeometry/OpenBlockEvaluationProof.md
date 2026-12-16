# Flatness and block points of restricted evaluation

`Langlands.AlgebraicGeometry.openBlockEvaluation` proves
[`OpenBlockEvaluationStatement`](OpenBlockEvaluation.md). It isolates a
step in Ngô's proof of Proposition 5.7.2, where simultaneous evaluation
uses the whole space of sections but the incidence conditions concern
parameters in an open subscheme. The theorem assumes flatness of the
simultaneous map $e$ and its stated evaluation identity at the chosen
field point. Interpolation and the codimension estimate lie outside its
scope.

Write $j_K : U_K \to A_K$ for the map on pullbacks along
$t : \operatorname{Spec} K \to B$. Both the open immersion $j$ and the
identity of $\operatorname{Spec} K$ are flat. Applying
`MorphismProperty.pullbackMap` gives flatness of $j_K$. Composition with
$e$ then gives flatness of $e_U$.

For a compatible pair $b : \operatorname{Spec}\Omega \to U$ and
$\varphi : K \to \Omega$, let $\tilde b$ be the induced map to $U_K$.
The two projections of $j_K \circ \tilde b$ are $j \circ b$ and
$\operatorname{Spec}(\varphi)$. Thus `pullback.hom_ext` identifies this
map with the lift in the evaluation hypothesis. It follows that
$e_U \circ \tilde b$ is the spectrum map of the joint evaluation
$E : K[\mathrm{Fin}(n)\times J] \to \Omega$.

Fix a block $i$. By the definition of `blockProjection`, a polynomial
$p \in K[J]$ belongs to the resulting prime ideal precisely when
$E(\operatorname{rename}(r\mapsto(i,r))(p))$ belongs to the maximal
ideal of $\Omega$. This ideal is zero since $\Omega$ is a field.
`MvPolynomial.eval₂Hom_rename` identifies the expression with evaluation
of $p$ at $x_i$ using $\varphi$ on coefficients. This proves equality
with the kernel by ideal extensionality, even when the projected point
is not closed.

The motivating passage is Ngô Bảo Châu, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS **111** (2010), pp. 103–104, proof
of Proposition 5.7.2 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
