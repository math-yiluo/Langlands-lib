# The auxiliary image of the geometric local Picard group

`GeometricPicardImageStatement` gives the auxiliary description of the
local component group in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §3.9, pp. 49–53. It combines the geometric Picard calculation with
the map to the group attached to a regular embedding with connected centre.

Start with a split pinning in good characteristic over an algebraically
closed field, the adjoint action, the characteristic map, a Kostant section
and a generically regular disc parameter. The group used on the original
side is the pullback of the regular centralizer. The statement includes
its identification with `localCentralizer` and the identification of the
functor of twists with `localPicard`. The comparison with the cameral root
functor satisfies `Cameral.IsComparison`.

The auxiliary group is the pullback of a smooth affine model of the root
functor for the auxiliary datum. It contains the original group as the
kernel of a smooth surjection to the split torus with character lattice
`Q D`. The same group maps work for every lift of the generic parameter.
There is at least one lift, and the Weyl group acts freely and transitively
on the lifts.

At each lift the conclusions `HasArcMonodromy` and `CameralDualResult`
come with `HasAuxiliaryArcImage` for that lift. In particular the two
component maps use branches over a common monodromy field. On geometric
Picard points the inclusion is an open and closed embedding. The auxiliary
component group is identified with auxiliary inertia coinvariants, and the
original component group maps injectively onto the image of the original
coinvariants there. The image also equals the component image from the
relative identity component for each finite-type presentation as specified
by `RealizesAuxiliaryImage`.
