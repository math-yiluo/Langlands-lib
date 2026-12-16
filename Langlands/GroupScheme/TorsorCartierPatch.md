# Beauville–Laszlo gluing for torsors along a Cartier divisor

`FppfTorsor.IsCartierPatch I i j` describes a square

$$
\begin{matrix}
K &\xrightarrow{j}&D\\
\downarrow i &&\downarrow\\
U&\longrightarrow&S .
\end{matrix}
$$

The square is cartesian. The ideal sheaf $I$ defines an effective Cartier
divisor $Z$ of $S$ and $U$ is its open complement. The morphism $D\to S$
is affine, its base change to $Z$ is an isomorphism, and the extended ideal
on $D$ again defines an effective Cartier divisor. Here `I.IsInvertible`
uses the affine local criterion of generation by a non-zero-divisor.

`FppfTorsor.CartierPatchingStatement` asserts that for such a square and
a flat affine group scheme $G$ locally of finite presentation over $S$,
`restrictPatch G i j` is an equivalence. Thus the pieces of a torsor
come with an identification from the $U$ side to the $D$ side on $K$.
Essential surjectivity means that any such triple is realized up to
isomorphism. Full faithfulness gives unique gluing of compatible arrows.
Local finite presentation is included to work with the fppf scheme torsors
of `FppfTorsor`, whose projections are themselves locally of finite presentation.
There is no Noetherian hypothesis or flatness assumption on $D\to S$.

## Derivation of the statement

This is a scheme formulation of the regular-element, affine-group case of
A. Bouthier and K. Česnavičius, *Torsors on loop groups and the Hitchin
fibration*, arXiv copy pp. 21–22, Lemma 2.2.11(b) (de Jong), registered as
`bouthier-cesnavicius-2022-loop-torsors`, SHA-256
`ec4b02a2b0821c28646c94699fa4b7eae24c5a07ed48ed1baecf1004934564b7`.

Indeed, take an affine open $\operatorname{Spec} A$ with equation $t$
for the divisor and write its inverse image in $D$ as $\operatorname{Spec} B$.
The image of $t$ generates an invertible ideal and hence is regular, as
can be checked at each stalk. Both power-torsion modules vanish. The map
$A/tA\to B/tB$ is an isomorphism by the hypothesis on $Z$. Multiplication
by $t^n$ identifies these quotients with the respective successive quotients
of powers, so induction gives isomorphisms modulo every positive power.
These are the concrete derived completion conditions of the lemma.
The other two rings are $A[1/t]$ and $B[1/t]$. The affine formulations
can be compared on a basis of smaller affine opens by full faithfulness
and glued by Zariski descent. The statement in Lean includes this passage
to schemes. This file does not prove the equivalence.
