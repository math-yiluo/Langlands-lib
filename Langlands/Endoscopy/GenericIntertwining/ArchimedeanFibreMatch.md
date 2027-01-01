# Complex affine positions at an arbitrary oriented crossing

`PinnedPath.matches_at` matches the transported angular spectrum of a fine
pinned model to the standard coarse spectrum at a single crossing between
any two chambers. The fine model has full split center and satisfies the
even entry condition. An identity representative identifies the refinement
of the starting chamber with this fine model. Both split parameters are
bounded, with the fine parameter a diagonal refinement of the coarse one.
`InnerRadial` requires the character of a signed line on positive reals to be
given by the inner exponent evaluated on the inner part of its cocharacter.

For each signed absolute line in the coarse fibre, `projected_coroot`
expresses the cocharacter as an inner component $B$ plus twice the coarse
degree times the outer axis. With inner exponent $x$, the affine position
has this coarse degree as slope and $x(B)/2$ as offset. Its angular label is
the absolute value of the weight in `angularAt_line`. The radial and circle
tests therefore read the diagonal character. By `coroot_at` and the angular
expansion, the same position satisfies the fine test with the fine degree.

The proof then uses `fibreLine_spec` to choose these positions on all
refined inversions. The coarse expansion is `complex_expansion_signed` for
this indexing, using invariance of degree under negation. Together the two
expansions give `RootSpectrum.matches_of_coroots`.

For unitary complex torus data whose outer exponent vanishes,
`innerRadial_torus` follows by evaluating the diagonal exponent on the sum
of the two split components. `matches_torus_at` uses this calculation and
the identity diagonalization of the torus parameters. It imposes no sign
condition on the crossing relative to the original positive system.
