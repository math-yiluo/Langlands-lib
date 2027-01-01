# Principal averages for the ordered transfer image

This internal argument concerns the ordered tests in AGIKMS §1.6
(pp. 21–22) as used in §5.4 (pp. 102–103). It gives two sufficient
geometric criteria for `ProductTests` on the measured reference chart.
The projection and symmetry hypotheses are explicit.

For a transfer coordinate, `TopProjection` requires finiteness of the
top automorphism group and that every fixed class belong to the projected
image. Local projection and restriction symmetry imply the latter
condition. The finite group average `project` takes values in that image,
fixes the image and is constant on orbits. A linear reading constant
on one orbit takes the same value on its average.

A `TestAction` realizes the automorphisms by pullbacks on connected
tests. Its `mean` averages the pullbacks. Passing to classes gives the
top average, so the resulting class is projected. Any linear map
constant on those pullbacks preserves the mean. Reindexing the finite
sum proves compatibility with an identification of the two spaces
intertwining the point motions.

For `Charts.ReferenceData`, compose `productClass` with the ambient
average. The range covers the projected image by surjectivity of
`productClass`. `Independent` requires each individual factor motion to
act by an ambient automorphism on tensor classes. Applying invariance of
the ambient average in one variable at a time shows that replacing both
tests by their means preserves the projected class.

`Separate` at a tensor says that every ambient translate of its class
is obtained by moving the two factors. Apply this at the tensor of
means. Its two principal classes are fixed, so `tensor_value` gives
the same stable reading on every translate. `projected_reading` now
identifies the value on the projected class with the product of the
two projected principal readings. This argument allows the original
principal readings to vary along their orbits.

`rectangular` applies this calculation to all tensors. For `exchange`,
identify the two connected spaces and intertwine their point motions
by a bijection of automorphisms. Pullback from the square still covers
the projected image. The specified ambient exchange swaps the tensor
classes before averaging, hence the two mixed tensors have equal
averages. The means of a diagonal test remain identified, so separation
on diagonal tensors suffices for the square condition. This gives the
second case of `ProductTests`, to which the polarization argument of
`LocalReferenceProducts` applies.
