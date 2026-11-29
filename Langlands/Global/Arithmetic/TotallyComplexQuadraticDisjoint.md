# Totally imaginary quadratic fields disjoint from a specified finite extension

`exists_totallyComplex_quadratic_disjoint_with_root` gives a quadratic intermediate field in the separable closure of a number field. Its radicand lies in prescribed nonempty open sets at finitely many nonarchimedean places of the base field. The resulting extension is totally imaginary and linearly disjoint from a specified finite subextension.

The proof chooses an extra finite place unramified in the specified extension. Weak approximation puts the radicand near a uniformizer at that place, near `−1` at every infinite completion, and in the prescribed sets. Its valuation at a place of the specified extension over the extra place is odd, so the radicand has no square root in that extension. Adjoining a square root inside the separable closure gives a degree-two field. The failure of containment implies that its intersection with the specified extension is the base, hence the two fields are linearly disjoint. A real embedding of the quadratic field would send the radicand to a square, contradicting the approximation at infinity.

This is the approximation with disjointness used in the number-field argument for Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), Proposition 6.14 and Lemma 6.29, printed pp. 332–334 and 373–374.
