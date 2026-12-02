# Lifting divisors on a smooth proper curve

The field and dual-number tests are the two spectra in the slice over the
base field. The augmentation is a section of the structure morphism.

Let \(D\) be an effective degree-\(d\) divisor on a smooth proper
geometrically integral curve \(C\) of arithmetic genus \(g\) over \(k\).
The bundle \(\mathcal O(D)\) has a section whose zero scheme is \(D\).
When \(d \ge 2g-1\), Riemann–Roch gives vanishing in degree one, and
cohomology above degree one vanishes because the curve has dimension one.
Given a line bundle on the base change of \(C\) to the dual numbers whose
restriction is isomorphic to \(\mathcal O(D)\),
`surjective_pullbackSection_dualNumber` lifts this section to the given
bundle.

The lifted section's zero scheme pulls back to the original divisor.
Every residue field of the dual-number base factors through the
augmentation, so this zero scheme is Cartier on every fibre. The
relative Cartier criterion makes it flat and finite locally free.
Its rank is \(d\) by base change. The dual of its invertible ideal is
the chosen line bundle by the zero-locus formula.
