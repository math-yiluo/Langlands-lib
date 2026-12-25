# Proof of the local quotient comparison

`Langlands.Stabilization.Ordinary.Local.approximationQuotient`
proves `ApproximationQuotientStatement`, the passage from the
character description on p. 121 to (8.7) on p. 122 of Arthur,
*A stable trace formula III*.

## The hypotheses

The finiteness of \(H^1(\Gamma,A)\) uses only that \(\Gamma\) is finite
and that \(A\) is isomorphic as a group to \((\mathbb C^\times)^I\). In
the application \(\Gamma=\operatorname{Gal}(\dot E/\dot F)\) and \(A\)
is the dual torus \(\hat T\).

The second assertion takes the arithmetic of pp. 121–122 as four
hypotheses.

* The surjection \(P\) with \(P(\text{neutral})=1\) stands for the
  identification of \(H^1(E/F,\hat T)\) with the character group of
  \(\dot T_V/\dot T_{V,\dot E}\) on p. 121. Only surjectivity and the
  value at the neutral class are used.
* Separation of points by continuous characters stands for Pontryagin
  duality for the locally compact abelian group
  \(\dot T_V/\dot T_{V,\dot E}\).
* The detection hypothesis at the first factor stands for the step at
  a place \(u\in U\) on p. 122. There the restriction of \(H^1(E/F,\hat T)\) to
  \(H^1(\dot E_u/\dot F_u,\hat T)\) is an isomorphism, and the local
  correspondence for tori makes \(H^1(W_{\dot F_u},\hat T)\) dual to
  \(\dot T_u\).
* The equality of the three restrictions of each \(P(c)\) stands for
  the identifications of the local data at the places
  \(u_0,u_1,u_2\in U\) with one local datum, p. 123.

## Finite relative cohomology

Put \(n=|\Gamma|\). For a left cocycle \(z\), take the product
\(a=\prod_{h\in\Gamma}z(h)\). Permuting the factors by left
multiplication by \(g\) gives
\[
  a=\prod_h z(gh)=z(g)^n\,{}^ga.
\]
Choose \(b\) with \(b^n=a\) by taking roots in each complex coordinate.
The cocycle \(d(g)=b^{-1}z(g)\,{}^gb\) represents the same class, and
the product identity gives \(d(g)^n=1\). All such representatives
inject into the functions from \(\Gamma\times I\) to the finite group
of \(n\)-th roots of unity. Their images exhaust \(H^1(\Gamma,A)\).
The coordinates are used only for taking roots and for this injection,
so they need not respect the action.

## Finiteness and restriction

The surjection \(P\) gives finiteness of the character group of \(Q\).
If its order is \(m\), evaluation at a point of \(Q\) takes values in
the \(m\)-th roots of unity. Character separation makes this evaluation
map injective, so \(Q\) is finite. Since the subgroup in the quotient
is closed, the quotient is \(T_1\), hence discrete.

Let \(\pi\) be the first local map. Every continuous character trivial
on its image is of the form \(P(c)\), with \(c\) forced to be neutral
by the restriction hypothesis. If \(\pi\) missed a point, its coset
would be nontrivial in the discrete group \(Q/\pi(T)\).
`Langlands.HarmonicAnalysis.CharacterSeparation.exists_discrete_character`
gives a character detecting this coset. Pullback gives a contradiction.

Finally the three local maps coincide because all characters take
equal values on their images of any given element. Multiplying the
four coordinate inclusions and applying the quotient homomorphism gives
the asserted product formula.
