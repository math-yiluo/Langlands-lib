# Signed lines over one relative wall

`RootModel.project_rayAt` compares a coarse standard classical model and a
standard fine model with full split center. The coarse model has `SplitShape`.
The lift from the coarse pair to a chamber and the lift from its refinement
to the fine model both have representative one. For every signed absolute
line, projecting its direction from the refinement gives the direction read
directly from the coarse model. Both expressions vanish on a line whose
coarse restriction is zero.

The proof evaluates the two covectors on integral cocharacters of the coarse
split center. The two lifts act trivially on the matrices, and the outer
inclusion adds a zero inner coordinate. The two evaluations are positive
multiples of the same dot product. This holds also for zero restriction,
where the chosen coarse root is zero. Spanning extends proportionality to
the whole split part, and normalizing cancels the positive factor.

For a pinned coarse path and a crossing of one oriented direction,
`signedLines_bijOn` restricts `RootModel.rayAt_bijOn` to the fibre described
by `WeylLift.mem_refinedDirections_cross`. This uses `SplitShape` and
`EvenEntries` for the fine model. A line projecting onto the crossed ray has
nonzero restriction and so belongs to the signed weight support.
`PinnedPath.fibreLine` chooses the inverse on this fibre. `fibreLine_spec`
gives its bijection from refined inversion directions to the signed lines
and verifies recovery of each fine direction. Values of the inverse outside
the fibre are unspecified.
