# Naturality of the extension through reordering and the quotient

`MainDiagram.extensionDescent` proves `ExtensionDescentStatement`, the two
squares of Step 5 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 6.5.1, pp. 117–118
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The identification $e$ goes from the Weyl-translated column to the
original one. Write $e_2,e_1,e_I$ for its components and use primes for
arrows of the translated column.

## Reordering

Let $d,d'$ denote the reordering operators. To prove
$e_1 d'f=d e_2 f$, apply the injective target equivalence of
`ReorderModels`. The four arrow formulas turn the equality into

$$
 I_Q(w\Phi_0)\, R'_0 h = R_0\, I_P(\Phi_0) h,
 \qquad h=\texttt{translatedSource}(f).
$$

Here $R'_0$ and $R_0$ are `Y.right 0` and `Y.left 0`, and $w\Phi_0$
is `Y.atTarget 0`. The theorem `reorderNaturality` gives this equality
using closedness of the source Levi, the common convergence data and
regular continuation.

## Quotient

Write $p,p'$ for the quotient arrows. To compare $e_I p'f$ with $p e_1 f$,
unpack the two subtypes defining a smooth section, evaluate at each $x\in G$
and apply the injective coordinate map `QuotientModels.value`. For the
translated slice $v=\texttt{translatedSlice}(x,f)$ the two values become

$$
 (a\otimes 1_Z)(q\otimes q_0)v
 \quad\text{and}\quad
 (q\otimes q_0)(A\otimes 1_T)v.
$$

`TensorProduct.map_map` composes on each factor. Both residual maps reduce
to $q_0$. On the GL factor, `LinearMap.ext` turns the assumed equality on
vectors into $a\circ q=q\circ A$. Thus the values agree at every $x$,
which proves the second square and completes `e.Natural`.

The model formulas, including the action at the maximal induction, and
GL descent are hypotheses. Constructing the normalized isomorphisms and
identifying the maximal action with the paired extension of Lemma 6.3.1
are separate steps in the application.
