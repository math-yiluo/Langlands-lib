# Proof of the ordinary comparison along a line

`ordinaryLine` proves `OrdinaryLineStatement`: under the residual bound,
the hereditary cells `OrdinaryCells` and the line data `RegularLine` for
every nonzero inducing functional, the signed source satisfies
`SignedSource.Ordinary`. The proof combines two pieces of information:
the comparison of the Jacquet evaluations at zero supplied by
`RegularLine`, and the number of independent `(U, χ)`-functionals on each
induced class supplied by heredity. It uses `JacquetTest.nonzero` from
`OuterJacquetTest`, `InducedWhittaker.slice`, `InducedWhittaker.heredity`
and `InducedWhittaker.pieces` from `InducedWhittakerProof`, and
`signedBlockLines` from `SignedBlockLines`.

## The equation at zero

`RegularLine.values` unpacks `RegularLine`. The family of line
evaluations has the prescribed subgroup, character and inducing
functional, its representation at zero is `τ` and its regular operator at
zero is the normalized operator `T`; after these identifications the
cell of the family is the required cell. Its source family gives the
continued Jacquet integral `Λ` at zero on that cell (the long
representative lies in the compact subgroup of the family), the target
value `Λw` at zero is the continued integral assumed in `RegularLine`, and
`PairAssembly.PinnedLine.whittaker`, applied to the pinned comparison at
the point `s` of the continuation set together with the Arthur factor
decomposition, the transport of Euler weights, the enumeration of the
inversions and the rescaling near zero, gives the Whittaker equation
`w.WhittakerEquation τ T Λ Λw`. The long representative also lies in `H`.

`RegularLine.table` turns these values into `TableEquationData` once one
of two rank alternatives is known. If the space of `(U, χ)`-functionals on
the source induction is a line, `JacquetTest.nonzero` shows that `Λ` is
nonzero: `ω` is nonzero, the inflated representation is smooth, the
parabolic and the integration domain are closed, the cell map is an open
embedding and the restricted character has open kernel. If that space has
dimension two, it is finite dimensional of dimension at most two, and
`H`, the exterior involution `δ` and the long representative in `H` give
the second alternative.

## The dimensions

`InducedWhittaker.Cells.equiv` is Bruhat heredity
(`InducedWhittaker.heredity`): under `Cells`, the `(U, χ)`-functionals on
the normalized induction are linearly equivalent to the `(N, ψ)`-functionals
on the Levi representation.

`TablePlace.SignedSource.OrdinaryCells.equiv` writes the class as the
support of a residual occurrence and treats the two branches of
`OrdinaryCells`. On the full group, `Cells.equiv` identifies the
functionals on the induced class with the functionals on the inducing
representation. On the identity subgroup `P.H`, which is open and hence
locally compact, `Cells.equiv` applies to the restricted parabolic and
character; `InducedWhittaker.pieces`, using the involution outside `P.H`
that preserves `(U, χ)` and the decomposition of the group into `P.H` and
its translate, gives two copies of the component space of the induction
to `P.H`. Composing, the functionals on the induced class are linearly
equivalent to two copies of the functionals on the inducing
representation, and `U ≤ H`, `P.parabolic ≤ H` and the involution are
retained. No bound on the dimension of the inducing representation is
used here.

The private lemma `dimensions` takes the general linear part:
`signedBlockLines` shows that the `(A, α)`-functionals on the general
linear product form a line, so `InducedWhittaker.slice` identifies the
inducing functionals with the `(N₀, ξ)`-functionals on the residual
part. If the induced class has a nonzero `(U, χ)`-functional, the
equivalences of `OrdinaryCells.equiv` make the inducing space nontrivial,
so the residual space is nontrivial, and the residual bound
`Outer.AtMostOne` makes it a line. Hence the induced space has dimension
one, or dimension two in the second branch.

## The conclusion

For a class with a nonzero `(U, χ)`-functional, `ordinaryLine` chooses a
nonzero inducing functional `ω` and applies the hypothesis to obtain the
generic realization, the lift with the prescribed residual shift and the
line data. `modelFunctionals` identifies the functionals on the
induction of the generic model with those on the induction of the
parabolic model, since recasting a section does not change its
underlying function; it therefore transports the dimension, and the
membership criterion of the generic model transports
`P.parabolic ≤ H` to its parabolic. `RegularLine.table` then gives
`TableEquationData` for the normalized operator, which is the required
conclusion.
