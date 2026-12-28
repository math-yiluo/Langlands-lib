# Realizing individual orbit choices in a measured system

Arthur, *A stable trace formula II. Global descent formulas*, §2,
Corollary 2.2(a), pp. 25–26, (2.8), uses a unipotent component in a
Jordan decomposition at each rational semisimple class. The following
gives a way to use such choices in the measured formulation of (2.8).
The projection is the one in *A stable trace formula I. General
expansions and coefficients*, §2, (2.4)–(2.6).

`InvariantTerm.OrbitValue` allows any unipotent coordinate whose
ordinary distribution equals the prescribed one under Jordan
transport. The scalar is the endoscopic coefficient summed over the
local component orbit, divided by the order of the quotient of rational
points of the full and connected centralizers in the quotient group.
By `orbitValue_iff` this scalar equals `endoscopicValue`. The converse
uses the coordinate obtained by inverting the ordinary correspondence.

`OrbitSelection B h R g` asks for such a realization of \(g(d)\) at
one bounded lift with comparison inputs for each class \(d\) admitting
a bounded lift at the levels of \(B\). An auxiliary predicate \(R\)
specifies any additional condition on the term used, such as a central
presentation. `exists_iff` characterizes existence by the availability of
these slices. Its construction uses zero at classes without bounded
lifts, where the definition allows any value.

For a noncentral semisimple part, assume `RationalOrbitData`, the
descendant levels and unipotent projection statements, the descendant
dimension statement and induction over the smaller cases of the system
(II, p. 15). `selection` realizes the function from ambient projection
when \(R\) is unrestricted. `eq_of_selection` proves that any selection
agrees with it at classes admitting bounded lifts.

`eventually_measured` works also at central semisimple parts, using
`RationalOrbitData` and just the levels and unipotent projection
statements. For all sufficiently large \(S\), uniformly in the remaining
data, nonzero quotient weight implies the existence of a bounded lift.
Choose the witnesses of the selection at these classes.
`MeasuredSystem.ofProjection` constructs a measured system with the
original ambient levels and raw family, preserving \(R\) and the selected
endoscopic values at every contributing class.

If endoscopic descent holds for this measured system,
`InvariantSum.hasRationalSum` yields the formula for \(g\) with finite
weighted support and arbitrary outer representatives. Indeed, the
weighted functions are equal pointwise by invariance of the quotient
indicator and agreement at nonzero weight. This last implication leaves
the proof of endoscopic descent for the system separate.
