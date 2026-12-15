# Orbital integrals of functions with the traces of a central measure on K

In `Langlands.RealReductive`, the proof of `regularizedMeasureOrbital` equips
`⊤ : Subgroup G` with its Borel measurable structure locally. The multiplier
limit theorem uses this structure, while the orbital integrals in the conclusion
use the given Haar measure on `R.zeroGroup`.

The proof applies `regularizedMeasureOrbitalReduction` to tempered orbital
separation, the multiplier limit theorem and regular orbital approximation, in
that order. The reduction compares the regularizations of the test function
and the central measure. Their difference pairs to zero with every tempered
character in the separation theorem, hence has zero regular orbital integrals.
Testing against the smooth approximations and passing first to the multiplier
limit and then to the orbital limit gives the formulas with the prescribed
centralizer mass. This is the comparison in Clozel–Labesse, *Orbital integrals
and distributions* (2011), Theorem 2.2, pp. 109–110.
