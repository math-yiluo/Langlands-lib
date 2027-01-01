# Iwasawa height and the action on an enclosing grade

`Facet.outerMassStatement` proves `OuterMassStatement` from
`FacetHeightLawAssembly`. For a fixed inclusion, the probability of height
\(H\) and permutation \(\sigma\) on the enclosing grade of depth \(d\)
is the same over the two fields. Each probability uses the Haar measure
of its own compact as denominator.

## Comparing fibres

In each field `heckeFormulaReduction` uses the orbit identities
`heckeOrbit`, the double coset indices `iwahoriIndex` and the Bernstein
module `bernsteinRealization` to compute the normalized height law on a
translate of the grade kernel. For two graded translations with common
grade maps and central height parameter, `heckeIndex` supplies indices
from the first realization. Both formulas apply to these same indices,
so `fibreLaw_translation_of_hecke` identifies their values.
`fibreLawStatement_iff.mpr` allows right multiplication by compact
elements with matching actions on all grades. They have zero central
height and compose the original grade maps with the same maps on both sides.

## Retaining the enclosing permutation

`outerMass_of_inputs` uses the joint action on all inner grades and
the single enclosing grade. By `inclusionImage` the two joint images
coincide. Local constancy and compactness make this image finite.
Haar invariance assigns equal probability to all its elements.

For matching elements of the image, `kernelRefinement` in each field
identifies the height law on a coset of the joint kernel with that on
the corresponding coset of the inner grade kernel. Equality of the
first coordinates lets the fibre comparison apply to these latter laws.
Summing with the common weights over image elements whose second
coordinate is \(\sigma\) gives the claimed joint probability.
