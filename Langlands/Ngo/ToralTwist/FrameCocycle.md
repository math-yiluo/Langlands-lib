# Transition matrices and invariant columns

`GradeDescent.Frames.cocycle` and `GradeDescent.piece_exists` implement descent
for one degree in a system of equivariant coordinates. They use `FrameScheme`
for the linear frames, `FramedGluing` for representable functors and
`MatrixDescent` for actual module sheaves.

## Two changes of frame

Write $A,B$ for the matrices of two linear frames in an outer frame. Replacing
the outer frame by its translate by $d$ multiplies both matrices on the left
by $R(d)^{-1}$. Therefore $B^{-1}A$ is independent of that choice. Applying
`Model.glue` to the general linear scheme gives `Frames.ratio`. Naturality and
the cocycle law follow by testing in outer frames, where the latter reads
$C^{-1}B\,B^{-1}A=C^{-1}A$. `transitionMat_eq` passes between arrows with a
common composite and points over a fixed base. This gives precisely the
matrix cocycle required for the free sheaf on the linear frame cover.

`Coordinates` describes a family of columns $v(x)$ in outer frames on points
of a scheme $Y$ over the base. They transform by the same left action as the
matrices. Thus $A^{-1}v(x)$ is independent of the outer frame. Gluing into
the vector group produces `Coordinates.column`. The column for the second
linear frame is the product of `ratio` with the column for the first frame.
Consequently the columns give compatible sections of the descended module on
tests with a linear frame. `Coordinates.exists_section` glues these sections
to one universal section over $Y$. On the identity lift of any outer frame the
column is the original $v(x)$.

## From local coordinates to a global bijection

`Piece` records the module, descent comparisons and universal section in a
single degree. To detect equality of two sections on all outer frames,
`Piece.ext_on` first pulls back to tests admitting linear frames. There it
suffices to compare columns, which is possible by `Model.ext_on`.

`evaluate` pulls back the universal section in each degree. If these evaluations
are bijective on framed tests, `evaluate_bijective` first checks injectivity
by restricting to outer frames and applying `framed_ext`. For surjectivity,
restrict a tuple of sections to each framed test and choose its preimage.
The choice uses only a proof of existence for the same equation regardless
of the frame. Injectivity on the smaller test proves compatibility under
restriction. `Formula.existsUnique` glues the resulting points of $Y$, and
`Piece.ext_on` checks that the glued point gives the original tuple.
