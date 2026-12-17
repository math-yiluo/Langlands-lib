# Restriction to the deck translates of framed cameral discs

Ngô's Corollary 4.9.4 expresses the global defect by invariant sections
of a normalization quotient (*Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS **111** (2010), printed p. 70). The passage to
local contributions used in Proposition 5.7.2 (pp. 103–104) requires
keeping track of the action when the cameral cover is split over a
covering of the curve. This module gives the restriction map and the
equivariance calculation for this step.

Let \(Y\) be a scheme over a field \(K\) and \(\xi: Z\to Y\) an
equivariant morphism for actions of \(W\rtimes\Theta\), where \(W\) is
the Weyl group and \(\Theta\) acts through automorphisms of the root
datum. Write \(D\) for the global sections of
\(\operatorname{coker}(\mathcal O_Y\to \xi_*\mathcal O_Z)\).
For each \(i\) choose an invariant arc \(a_i\) whose cameral algebra
is finite over \(K[[t]]\), and maps \(f_i,p_i\) from the spectra of
its cameral and normalized cameral algebras to \(Y,Z\), respectively.
The maps commute with the normalization maps and respect the ground
field. They give a restriction \(r_i\) from \(D\) to the quotient
\(Q_i\) of the normalized algebra by the image of the cameral algebra.

Let \(F_g\) denote pullback on \(D\) by \(g^{-1}\).
`framedCameralRestriction` is the linear map
\[
  E : D\longrightarrow \prod_i (\Theta\to Q_i), \qquad
  E(x)_{i,\theta}=r_i(F_{\operatorname{inr}(\theta)}x).
\]
`framedCameralRestriction_apply` gives this coordinate formula.
Suppose \(f_i,p_i\) intertwine the Weyl actions, with a Weyl element
\(w\) acting on the spectra via the algebra actions at \(w^{-1}\).
`framedCameralRestriction_action` then gives, for \(g=(w,\eta)\),
\[
  E(F_g x)_{i,\theta} =
  \operatorname{quotientAction}_{a_i}(\theta(w))\,
  E(x)_{i,\theta\eta}.
\]
Indeed, contravariance of pullback gives \(F_g F_h=F_{gh}\).
The proof factors \(\operatorname{inr}(\theta)g\) as
\(\operatorname{inl}(\theta(w))\operatorname{inr}(\theta\eta)\)
and applies `Local.restrictCameralSections_action` at the chosen frame.

For finite \(\Theta\), a finite index type with a `Fintype` structure,
and finite-dimensional local Lie defects,
`framedCameralRestriction_sum` applies `deckLieDefect_sum` to this
map **assuming it is bijective**. The equivariant normalization defect
for the dual of the deck character action then equals
\(\sum_i\operatorname{lieDefectDimension}(a_i)\). This includes the
empty index type. The geometric construction of the frames and the
proof of bijectivity are separate inputs.
