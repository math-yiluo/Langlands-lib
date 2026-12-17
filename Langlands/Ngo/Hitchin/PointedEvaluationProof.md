# The evaluation square at a fixed mark

`Langlands.Ngo.Hitchin.pointedEvaluation` proves
[`PointedEvaluationStatement`](PointedEvaluation.md). The argument isolates
the geometric step in Ngô Bảo Châu, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS 111 (2010), §5.3.1 and Lemma 5.3.2, pp. 93–94
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Ngô restricts the parameter scheme to the open regular at infinity. Here we
keep the entire parameter scheme and restrict the toral fibre. The proof
assumes the stated properties of evaluation over a general ground scheme
$B$. The degree estimate used to establish surjectivity of linear evaluation
in the paper is separate.

## Constructing the map and its pullback square

Write $e:A\to C_x$ for `evaluateAtMark`, $p:T_x\to C_x$ for the pullback
of $\pi:T\to C$ to the fixed mark, and $W\subseteq C_x$ for the inverse
image of the regular semisimple open in $C$. By the first projection of the
lift defining $e$, the open `regularAt` is $U=e^{-1}W$. The square of $p$
over $\pi$ is cartesian by `family_isPullback` applied to $\pi$ along $x$.
Its commutativity identifies `regularToralFibre` with $V=p^{-1}W$.

The diagram used in `pullbackOverOpen` is

$$
\begin{matrix}
P &\xrightarrow{g}& V &\longrightarrow& T_x &\longrightarrow& T \\
\downarrow && \downarrow && \downarrow p && \downarrow\pi \\
U &\longrightarrow& W &\longrightarrow& C_x &\longrightarrow& C .
\end{matrix}
$$

The whole rectangle is `pointed_toral_isPullback`, with top map the
universal pointed lift followed by `cameralLift`. The two squares on the
right form a pullback by pasting the restriction of $p$ to $W$ with the
fibre square. Their universal property gives $g$ and the required equality
of maps to $T$ (`lift_fst`). Cancelling this rectangle by `IsPullback.of_right'`
shows that the left square is cartesian. Paste it vertically with the
restriction square of $e$ over $W$. The resulting square has left side
`forgetLift`, right side `regularToralMap` and bottom side $e$.

## Passing to the ground scheme

Smoothness and geometric irreducibility of the fibres of $e$ pass to $g$
by base change. Suppose also that $t:T_x\to B$ is smooth with geometrically
irreducible fibres and $V\to B$ is surjective. This open restriction of $t$
is smooth. It has geometrically irreducible fibres because after every
field base change each fibre is a nonempty open of an irreducible scheme.
Mathlib supplies this implication for an open immersion with surjective
composite.

The square commutes over $B$, so the structure map through $A$ equals
$P\xrightarrow{g}V\to B$. Both factors are smooth and hence universally
open. Composition of smooth maps and `GeometricallyIrreducible.comp`
give the two conclusions for $P\to B$.
