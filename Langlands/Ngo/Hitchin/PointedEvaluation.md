# The pullback square at a fixed mark

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), pp. 93–94, §5.3.1 and Lemma 5.3.2, uses evaluation at a
fixed point of the curve to study the pointed parameter space.
`Langlands.Ngo.Hitchin.PointedEvaluationStatement` isolates the pullback
argument over a general ground scheme $B$.

Let $x:B\to X$ be a section. The map `fixedMark` composes $A\to B$
with $x$. Given a characteristic $a:A\times_B X\to C$ over $X$,
`evaluateAtMark` is the map $e:A\to C_x$ obtained by evaluation at
this mark, where $C_x=C\times_X B$. For $\pi:T\to C$ over $X$, let
$V\subset T_x$ be the preimage of the regular semisimple open of $C$.
`regularToralMap` is the restriction to $V$ of $\pi_x:T_x\to C_x$.

The assertion identifies the pointed base $P$ over $A$ by a cartesian
square
$$
\begin{matrix}
P & \xrightarrow{g} & V \\
\downarrow && \downarrow \\
A & \xrightarrow{e} & C_x .
\end{matrix}
$$
The composite of $g$ with the map to $T$ must be the universal lift at
the mark followed by the toral projection of the cameral cover. Using
$V$ in this square restricts the image in $A$ to the open regular at the
mark. Equivalently one can first restrict $A$ to that open, as in §5.3.1.

If $e$ is smooth with geometrically irreducible fibres, the statement
asks for the same properties of $g$. If $T_x\to B$ is also smooth with
geometrically irreducible fibres and $V\to B$ is surjective, it asks
for the same properties of $P\to B$. These implications express stability
under base change, passage to a fibrewise nonempty open and composition
of smooth morphisms with geometrically irreducible fibres.

For the application over a field in Lemma 5.3.2, the bound
$\deg D>2g$ enters the surjectivity of the linear evaluation map on
the Hitchin base. A surjective linear map has affine-space fibres.
The geometric implication here separates that evaluation input from
the formation of the pointed space.
