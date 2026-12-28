# A Jordan block with trivial local rational component group

The ordinary Jordan basis in James Arthur, *A stable trace formula II.
Global descent formulas*, §1, pp. 11–16, is indexed by component
orbits of unipotent distributions. When the local rational component
group is trivial there is one index for each unipotent basis vector,
including nonorbital vectors. We give a criterion for fitting this
family into the ambient basis of *A stable trace formula I. General
expansions*, §1, pp. 15–19, with the prescribed orbital normalizations.

Fix ordinary germ transport. `independent_of_subsingleton` proves
linear independence of the transported family. Evaluate any finite
relation on a lift of each descendant test. Triviality of the component
group identifies each evaluation with the corresponding unipotent
evaluation, by `agrees_of_subsingleton`. Independence downstairs forces
the relation to vanish. In particular a nonzero multiple of a given
form can occur for at most one coordinate and one multiplier. The
argument uses the lifts supplied by germ transport and requires no
additional closure of the test space under conjugation.

Choose units \(w\) rescaling the invariant vectors and fixing the
regular orbital vectors. Fix the part and the semisimple class of the
slice. `NeutralInput` requires two conditions.

1. The span of the transported family equals the original block space.
2. Every prescribed orbital form in the block, multiplied by its
   specified unit, occurs in the transported family.

`neutralInput_iff` proves that these conditions are equivalent to the
existence of an assembly of the rescaled basis realizing the Jordan
family on this slice. Rescaling by units preserves the original block
space by the two span inclusions. Fixing regular forms preserves germ
transport. Hence the range in a realizing block gives both conditions.
Conversely, `NeutralInput.block` takes the independent transported
family as the new block. Installing it while leaving all other blocks
of the rescaled basis unchanged gives the required realization.
