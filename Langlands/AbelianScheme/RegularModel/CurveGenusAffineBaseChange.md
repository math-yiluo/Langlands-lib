# Arithmetic genus over a finite scalar algebra

`arithmeticGenus_comp_spec_algebraMap` applies the dimension formula for a tower
of fields to the first cohomology of the structure sheaf. The scalar action for
the composite structure map is the restriction of the action for the original
map by naturality of the affine global-sections isomorphism.

`arithmeticGenus_pullback_of_affine_algebra` uses
[flat base change for cohomology](https://stacks.math.columbia.edu/tag/02KH) over
the field of definition. A basis of the original first cohomology identifies the
base-changed cohomology with a finite product of copies of the scalar algebra.
Taking dimensions over the second field gives the product formula. This
allows the scalar algebra to be the reduction of a tensor product of fields.
