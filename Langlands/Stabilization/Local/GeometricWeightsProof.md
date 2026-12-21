# Proof of the rational weight identity

`Langlands.Stabilization.Local.geometricWeights` proves
`GeometricWeightsStatement`. The matching argument makes precise the
passage to a stable class used in Mœglin–Waldspurger, vol. 2, X.3.2,
printed pp. 1152–1153. The coefficient calculation uses the explicit input
of vol. 1, I.4.17 (5), p. 112.

## Transporting strong regularity

Given a geometric twisted conjugator taking \(p\) to \(q\),
`geometric_square` gives an inner isomorphism intertwining the two
adjoint automorphisms over an algebraic closure. Compose a preserved
Borel pair for the first automorphism with this isomorphism. The two
commuting squares for that pair then give the squares needed for twisted
semisimplicity at \(q\).

`regular_of_geometric` uses `TwistedElliptic.Centralizer.full` to form
the full centralizer of \(q\) over the original field. Representation of
the fixed subgroup commutes with base change. The geometric square
therefore identifies the two geometric centralizers by uniqueness of
representatives of a subgroup functor. Commutativity descends from the
full geometric centralizer. For toricity, transport the isomorphism to the
identity components using `IdentityComponent.baseChangeIso`, then descend
the torus property from the algebraic closure. This distinction allows for
a disconnected full centralizer.

## Matching and counting

`NormData.locus_eq_fiber` with `normClass` identifies the matching row
through \(g\) with the regular points of its geometric class. The transport
argument supplies the regularity of every rational point of that class.
`rowTransversal` now uses membership, covering, and separation of the row
representatives to construct `StableRepresentatives` with the same finite
set of representatives. The equivalence `classesEquiv` between this
transversal and \(X(g)\) gives `finiteX` and `k_eq_card`.

## Summing the shares

Apply the counting result anew at each representative \(y\) of the row,
so that every \(k(y)\) equals the positive cardinality \(n\) of the same
transversal. The finite sum defining `fullVolume` equals \(c_y q_y\) by
`centralizerCount_eq`, where \(c_y\) is the rational component index and
\(q_y\) is the mass of the neutral quotient.

Write \(o\) for the order of the outer automorphism group, \(r\) for
the endoscopic class count and \(v\) for the endoscopic quotient mass.
Substitute the hypothesis I.4.17 (5) for \(i\) in the coefficient
\(B=i o r^{-1}v\) of X.3.2 (1). The calculation `distribute` gives
\[
 \frac{B}{n}
   = d(\theta)^{-1}\frac{c_y q_y}{n^2}
   = d(\theta)^{-1}\left(\frac{c_y}{n}\right)^2\frac{q_y}{c_y}
   = d(\theta)^{-1}x(y)^2 i'(y).
\]
Only positive counts and the positive mass \(v\) are cancelled.
This yields the square in the lemma on p. 1152 directly, without using
the intermediate display with \(x(\gamma)^{-1}\) on p. 1153.
Each of the \(n\) summands is \(B/n\), so their sum is \(B\).
