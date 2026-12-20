# The auxiliary component image at a cameral lift

`AuxiliaryArcImageStatement` specializes the comparison of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.9, pp. 51–52, to the disc groups
represented by the cameral root functors. The auxiliary datum is the regular
embedding with connected centre. Its characteristic parameter and geometric
lift are obtained by restriction.

Let the residue field be algebraically closed and of good characteristic.
Take an arc with finite cameral algebra and nonzero generic discriminant, and
an affine smooth model of the original root functor. Assume the indicated
affineness and smoothness on the disc and that the generic comparison with
the fixed Weil restriction is an isomorphism. A single auxiliary root model
and a single sequence of disc groups work for all the lifts in the statement.
The first map is a monomorphism identifying the kernel on test schemes.
The second is smooth and surjective onto the split torus with character
lattice `Q D`.

For a free cameral lift with `CameralDualResult`, `HasAuxiliaryArcImage`
gives the auxiliary monodromy and equality of the two monodromy fields.
`RealizesPointedComponents` requires a branch over that common field whose
values on toral functions give the chosen lift. On each side the map to
components is a surjection with finite kernel. Its values on loop classes
are computed by the corresponding branch.

On the original side the kernel is precisely the kernel of the map on
inertia coinvariants. On the auxiliary side the map to components is
bijective. `RealizesAuxiliaryImage` gives an open and closed embedding on
geometric Picard points, injectivity on components and the formula for the
image in auxiliary coinvariants. The component image agrees with that of
the relative identity component for every finite-type presentation in the
statement. These conclusions concern the geometric topologies provided by
the presentations. The cameral duality hypothesis is an input here.
