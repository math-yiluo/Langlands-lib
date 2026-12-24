# The K-condition on the central quotient

`QuotientFrame.family` constructs the K-family underlying the quotient by
an induced central torus, as needed for the central data of Arthur, *A stable
trace formula II. Global descent formulas*, §1, pp. 11–13. The construction
applies over any field of characteristic zero. It keeps the same component
indices and simply connected covers. It concerns the K-condition before
specifying localization or adelic data.

For a descended frame the cochains are unchanged. For each base component
and each continuous cocycle in its simply connected cover,
`ComponentQuotient.sameImage_iff` preserves the criterion for any index to
represent its class. The original existence and uniqueness of that index
thus give `QuotientFrame.frame_isK`.

The frame class also contains inner changes of the descended frame.
`sameImage_of_equivalent` transports a witness by multiplying it on the
left by the projected twisting point, and uses the inverse point for the
reverse direction. In `isK_of_equivalent` the cocycle identity follows by
cancelling the adjacent Galois translates of that point in the simply
connected group. Local constancy is part of the new frame. This extends
the K-condition from the chosen frame to every member of the class.
