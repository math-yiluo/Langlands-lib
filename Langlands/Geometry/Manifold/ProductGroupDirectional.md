# Invariant directional derivatives in independent group variables

The module `Langlands.Geometry.Manifold.ProductGroupDirectional` treats two real Lie
groups \(G\) and \(G'\), modelled on normed real spaces \(E\) and \(E'\) and smooth of
infinite order, and their product \(G \times G'\) with the product model. For a Lie
algebra element \(W\) and a complex function \(f\), `groupDirectionalValue W f g` is the
derivative at the identity of \(h \mapsto f(gh)\) in the direction \(W\), so the
invariant derivative along the right orbit. On the product, the Lie algebra is
\(\mathfrak g \times \mathfrak g'\); the elements \((X,0)\) and \((0,Y)\) are the
directions supported in one factor. All functions below are complex valued and
smooth of infinite order on \(G \times G'\).

## Statements

`groupDirectionalValue_prod_fst`. For \(X \in \mathfrak g\) and \((g,h) \in G \times G'\),
the derivative of \(f\) along \((X,0)\) at \((g,h)\) is the derivative along \(X\) at
\(g\) of the section \(x \mapsto f(x,h)\).

`groupDirectionalValue_prod_snd`. For \(Y \in \mathfrak g'\), the derivative of \(f\)
along \((0,Y)\) at \((g,h)\) is the derivative along \(Y\) at \(h\) of the section
\(y \mapsto f(g,y)\).

`groupDirectionalValue_prod_commute`. Assume in addition that \(E\) and \(E'\) are
finite-dimensional and \(G\), \(G'\) are Hausdorff. Then the derivatives along
\((X,0)\) and \((0,Y)\) commute on \(f\), as functions on \(G \times G'\).

For words \(w = [X_1,\dots,X_k]\) in \(\mathfrak g\) or \(\mathfrak g'\), the iterated
derivative applies the letters from the right, \(X_1(\cdots(X_k f))\), via
`List.foldr`.

`contMDiff_foldr_groupDirectionalValue_prod_fst` and
`contMDiff_foldr_groupDirectionalValue_prod_snd`. The iterated derivative of \(f\) along
a word of first-factor directions \((X_i,0)\), or of second-factor directions
\((0,Y_i)\), is smooth.

`foldr_groupDirectionalValue_prod_fst` and `foldr_groupDirectionalValue_prod_snd`. The
iterated derivative along a word of first-factor directions, evaluated at \((g,h)\),
is the iterated derivative along the same word in \(\mathfrak g\) of the section
\(x \mapsto f(x,h)\) at \(g\); similarly for the second factor and the section
\(y \mapsto f(g,y)\) at \(h\).

`foldr_groupDirectionalValue_prod_commute`. Under the hypotheses of
`groupDirectionalValue_prod_commute`, the iterated derivative along a first-factor word
\(u\) and the iterated derivative along a second-factor word \(v\) commute on \(f\).

## Proof

For the first factor, put \(F(z) = f((1,h)z)\) and let \(j : G \to G \times G'\) be the
inclusion \(x \mapsto (x,1)\). The chain rule along a smooth homomorphism
(`groupDirectionalValue_comp_hom`) gives that the derivative of \(F \circ j\) along \(X\)
at \(g\) is the derivative of \(F\) along the tangent image of \(X\) at \(j(g)\). The
tangent map of \(j\) at the identity sends \(X\) to \((X,0)\) (`mfderiv_prod_left`), and
left translation by \((1,h)\) commutes with right-orbit derivatives
(`groupDirectionalValue_leftTranslation`). The second factor is symmetric, with
`mfderiv_prod_right`.

For commutation, the tangent maps of the projections onto \(G\) and \(G'\) at the
identity are the coordinate projections (`mfderiv_fst`, `mfderiv_snd`). Smooth functions
separate tangent vectors at the identity (`eq_zero_of_forall_mvfderiv_eq_zero`), so these
tangent maps preserve brackets (`groupHomTangent_lie_of_separating`). Hence the bracket
\([(X,0),(0,Y)]\) has components \([X,0] = 0\) and \([0,Y] = 0\), and it vanishes. The
scalar commutator formula for invariant derivatives
(`groupDirectionalValue_commutator_of_vectorFieldCommutator`, with the commutator
calculus `smoothVectorFieldCommutator_proof`) expresses the difference of the two
iterated derivatives as the derivative along the zero bracket, which is zero. This
step lowers the smoothness of the Lie group structure to the order needed by the
commutator calculus.

The statements for words are proved by induction on the word. Smoothness is preserved
by each derivative (`contMDiff_groupDirectionalValue`). For the sections, each letter is
moved inside by the single-letter statement. For commutation, one first-factor letter is
moved across a second-factor word by induction on that word with
`groupDirectionalValue_prod_commute`; then the whole first-factor word is moved by
induction on it.

## Provenance

These are standard facts on left-invariant vector fields of a product of Lie groups:
the Lie algebra of \(G \times G'\) is the product \(\mathfrak g \times \mathfrak g'\) with
componentwise bracket, so the two factors commute. The module
`Langlands.Global.AdelicLeftIncrementEnvelopingAction` applies them to the function
\((m,x) \mapsto f(j(m)x)\), where the first-factor derivatives are derivatives along
left increments through a homomorphism \(j\) and the second-factor derivatives are
right derivatives.
