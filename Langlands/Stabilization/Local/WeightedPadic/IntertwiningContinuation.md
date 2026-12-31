# A common starting region for compact intertwiners

`StandardChart.commonStart` constructs a continuous parameter map which
acts on the given rational Levi by the prescribed twisted height. One open
region contains the image of an entire translate of the unitary torus.
Every admissible finite length unitarizable representation of the common
Levi admits a `ContinuedPair` on that same region.

Choose a common split component and root presentations of both parabolics.
Use the negative of the second split component cocharacter for the auxiliary
opposite parabolic. The root estimates for the Weyl invariant form give
nonempty cones, character decay and the squared modulus identity. Apply
`cone_start` before choosing the representation, using the presentation
measures pulled back from the actual common Levi construction.

For a given representation, transfer it to the literal point subgroup.
Saturate the domination bound under unramified twists and apply the
parabolic rationality theorem. Restrict its conclusion to the original
open set. As in `DynamicCommonLeviPresentationReduction`, pull back along
the character comparison and conjugate by the two compact picture
identifications. The operator square identifies this rational family with
the compact family of the actual standard integral. The identity on
ambient points for the Levi comparison shows that the transported
parameters have the required height evaluation.
