# Smoothness from tangent lifting and the orbit image

This module converts tangent lifting into scheme smoothness for the two
maps in `Langlands.Ngo.RegularOrbitStatement`.

## Geometric tangent criterion

`smooth_of_tangent_over_algClosed` works with morphisms between schemes
smooth over a field. Base change to one algebraically closed extension.
A nonempty complement of the smooth locus on the source after base change
would contain a closed point by the Jacobson property. Such a point is
rational over the extension field. The pullback description of tangent
lifts converts the hypothesis at the corresponding extension point to
tangent surjectivity there. The tangent criterion for smoothness then puts
this point in the smooth locus, a contradiction. Smoothness descends along
the faithfully flat field extension.

## The two morphisms

The Lie scheme is smooth because its coordinate ring is a symmetric
algebra on the finite dimensional cotangent space at the identity.
`IsKostantSection.smooth_base` uses the affine retract given by the section
and the characteristic map to deduce smoothness of the toral base. The
product of the group and this base is smooth. Thus `smooth_sectionOrbit`
applies the geometric criterion to `sectionOrbit_tangent` over an algebraic
closure and obtains a smooth map into the whole Lie scheme.

`regularOrbit_of_range` takes the additional hypothesis that this image
is the regular open. Factoring through the open immersion gives a smooth
surjection onto that open. By invariance and the section identity, its
composite with the restricted characteristic map is the second projection,
which is smooth by base change from the group. Smoothness of the restricted
characteristic map follows by descent along the smooth surjection.
