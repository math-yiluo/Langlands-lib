# The multiplicity-one component of a pointed model

`exists_multiplicity_one_component_of_point` takes a component through
the regular rational point of the closed fibre supplied by
`exists_regular_rationalPoint_modelClosedFibre`. The generic point of
the component generalizes that point. The spectrum of the local
ring at the point is integral, and its generic point maps to the
component's generic point. The stalk restriction along the spectrum
of a stalk is flat and surjective on stalks, so this generic local ring
is a field. Its length is one.

The reduced component is integral and proper over the residue field.
The rational point factors through the component. Its evaluation map
on the field of global functions is injective and splits the map from the
residue field, so the component's constant-field degree is one.

At the rational point, the kernel of the component's stalk map is
contained in the prime ideal corresponding to the generic point of
the ambient fibre stalk. This prime ideal is zero by regularity.
The closed immersion is surjective on stalks, so this stalk map is
an isomorphism and the component has a regular local ring there.

These are the multiplicity and constant-field assertions of the
Stacks Project, *Semistable Reduction*, Lemma 11.7 (tag 0CE8, p. 43).
