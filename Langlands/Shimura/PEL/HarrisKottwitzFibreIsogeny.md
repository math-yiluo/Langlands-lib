# Polarized isogeny classes within a regular fibre

For a fixed ordinary label $g$ and a regular elliptic triple class $i$,
consider the geometric fibre defined by `fixedPointRegularFibre`.
`fixedPointVirtualDatum` uses `traitVirtualTuple` and
`virtualDatumOfFixedTuple` to associate a rational polarized object to
each fixed point at the original residue Frobenius exponent times the
iteration number. `fixedPointIsogenyClass` cuts out those points of the
fibre whose objects are isogenous to a specified one. This implements
the grouping by virtual isogeny class of Kottwitz, *Points on some
Shimura varieties over finite fields*, §§16–17, at the level of sets.

`regularFibreEquiv_of_no_conjugators` proves the classification when
there is no pair of supporting local frames. A point in the geometric
fibre would give such a pair by `fixedPoint_tripleConjugators`. A point
of the parameter space would give an orbit, and `surjective_orbitOf`
would lift that orbit to a pair.

For the supported case there are two conditional steps.

* `isogenyClassEquiv_of_frames` assumes a surjective realization of frame
  pairs in one isogeny class, with the same equality relation as the
  projection to level orbits. Lift a point to frames and project to its
  orbit. The equality criterion gives injectivity, and lifting an orbit
  to frames proves surjectivity.
* `regularFibreEquiv_of_isogenyClasses` assumes a family of virtual
  objects indexed by a set equivalent to the product of the ambient and
  relative Hasse kernels. It requires that their isogeny classes cover
  the fibre, that different indices give non-isogenous objects, and that
  each class admits the level orbit parametrization. The map from an
  index and an orbit to the corresponding fixed point is surjective by
  coverage. Equality of images gives an isogeny between the objects, so
  the indices agree. The orbit parametrization then gives equality of
  the orbits. Reassociating the product gives `regularFibreParameters`.
