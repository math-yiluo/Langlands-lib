# Local toral lift at the twisted branch

Let \(G\) be a `GenericLift` over \(L\) of a tuple of sections. Assume
\(L/F\) is Galois, with the chart, cover and constant field maps forming
the indicated towers. The embedding of \(L\) in the local separable
closure at the twisted branch gives `localVector` by applying it to the
values of the generic vector. Injectivity preserves ambient regularity.
The formula `point_comp` for the quotient evaluation and the expansion
identity `localExtension_localPoint` give `localVector_image`.

Suppose the tuple represents a local parameter \(c\) and the ambient Weyl
order is invertible in the local separable closure. Choose a representative
of \(c\). It has the same quotient point as the local vector by the
meaning of `Represents` in `DiagonalEquation`. The nonvanishing of the
Levi root product of the local vector puts this point in the regular
locus, so `regularFibres_of_unit` identifies the two orbits. This is
`localVector_orbit`.

The decomposition homomorphism at the twisted branch intertwines the
field actions and gives the required local projection to \(\Gamma\) by
`comp_deckProj_localRestriction`. Thus `ToralGaloisAction.restrict`
constructs `localAction`. The inclusion of the endoscopic subsystem in
the original Levi and `RootInduction.weight_twist` allow `enlarge` to
view the same representation as `originalAction` for the original Levi.

For either prescribed action and invertible ambient Weyl order,
`latticeAction_eq` identifies the action in any corresponding toral
chart at the local vector with the global character action restricted
along the decomposition homomorphism. The two formulas are
`latticeAction_endoscopic` and `latticeAction_original`.
