# Root sections on the toral bundle

Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of Lemma 5.4.8
(printed p. 97), uses the fixed points of the root reflections on the split
cameral curve. This statement isolates the equation of a wall and the
reflection property. It applies before imposing a cameral equation.

Let $Z$ be a scheme over the base $S$. Choose an outer frame $s$ over
$Z$, a point $t$ of the toral bundle twisted by the line bundle $D$, and
a root $\alpha_i$ of the split root datum. A frame of the line and the
outer frame successively identify the coordinates of $t$ with a point
of the split Cartan space. `framedRootValue` evaluates the linear
polynomial `toralLinear R (Q.root i)` on this point. `RepresentsRoot`
requires that, on every test scheme over $Z$ with a line frame, the
pullback of the section in that frame is multiplication by this value.
The comparison includes the pullback isomorphisms for the structure
module and the composition of the two base changes.

`ToralWallSectionStatement` asks for a unique such section of $D|_Z$.
It also asserts that, for any Weyl action compatible with the line
frames (`IsLineTwistedAction`), the root reflection in the chosen outer
frame fixes the pullback of $t$ wherever the pulled back section is zero.
This assertion is functorial in test schemes, including nonreduced ones.

The construction uses the weight-one transformation rule of a root under
dilation to glue the local expressions. On the vanishing locus the
reflection formula $s_i(\lambda)=\lambda-\langle\lambda,\alpha_i^\vee\rangle
\alpha_i$ leaves every linear coordinate unchanged. The positive degree
argument for finding a zero on a smooth connected cover is separate, in
`MaximalMonodromyStatement`.
