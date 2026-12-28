# Support under a change of semisimple block bases

This calculation relates the support and admissibility conventions
in Arthur, *A stable trace formula I. General expansions*, §§1 and 5,
to the choices of vectors in *A stable trace formula II. Global descent
formulas*, §1, pp. 11–16, and the centrality condition in Proposition
2.1. It applies to the assembly of `InvariantBlockBasis`, which permits
arbitrary new bases inside the given blocks while preserving each
prescribed orbital vector.

For a part \(p\) let `overClasses` be the sum of the invariant block
spaces for a set \(L\) of ordinary semisimple classes. A distribution
in \(U_p\) belongs to this sum exactly when every nonzero invariant
coordinate lies over a class in \(L\). The proof identifies the sum
with the span of the selected vectors in the test dual, then uses
injectivity of the submodule inclusion and `Module.Basis.mem_span_image`.
The analogous `orbitalSpan` uses a prescribed set of orbital classes.
These two subspaces are unchanged under assembly, by equality of the
block spans and of the individual orbital forms, respectively.

Apply the first criterion to the endoscopic form of an extended
index. The support of the transfer row is the image of its coordinate
support under the embedding of the part. Its semisimple part lies in
a set \(Y\) of points exactly when the form is in `overClasses` for
the classes contained in \(Y\). Testing all \(Y\) proves equality of
the semisimple parts before and after assembly. Thus admissibility
is unchanged. Taking \(L\) to be the classes central in the quotient
proves `assemble_centralΔE`. These conclusions allow the individual
nonorbital entries of a transfer row to change.
