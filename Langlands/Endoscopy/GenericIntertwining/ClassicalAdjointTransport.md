# Relative transport of adjoint constituents

`ClassicalAdjointTransport` constructs the change of parameter and the
induced equivalences of weight representations for the relative lifts of
`ClassicalAdjointLift`. This is a matrix derivation of the compatibility used
for the adjoint local factors in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.2, 1.7
and Appendices A.3 and A.6.

## The parameter and its weights

Let `a` be a signed permutation with `L.Relative M a` and let `L` and `M`
have the same form `t`. Write `U = dualLift k a`. If `φ` is the dual Levi
cocycle of a parameter, `φ.transport` has value `U φ(g) U⁻¹`. This is the
cocycle obtained by conjugating the whole section of the L-group because
the diagram action fixes `U` (`dualLift_fixed`). Conjugation preserves the
defining form and determinant conditions even when `U` is in the outer
component. `Parameter.transport_bounded` proves the equivalence of boundedness
by taking compact images in each direction. `Parameter.transport_twist`
shows that a twist by the family `χ` is carried to the family obtained by
precomposing `χ` with the inverse weight map.

The weight `moveWeight a β` evaluates on `y` as `β` on `a⁻¹ y`.
`moveWeight_transport` proves the conditions of `ClassicalWeight.Transport`
and `moveWeight_eq` proves agreement with any such transport. In particular
the formula agrees with the relative weight labels of a path. Conjugation
`moveMatrix k a` acts by a monomial change of basis. An entry vanishes if and
only if the entry with both indices permuted vanishes after conjugation.
The coordinate weight identity then gives `moveMatrix_supported` for all
weights including zero and `moveMatrix_blocks` for Levi matrices.

## Two actions on one fibre

`constituent` is the subpair on the matrices of the dual Lie algebra supported
on differences of restricted weights equal to `β`. It has zero monodromy.
`constituent_continuous` restricts the continuous adjoint representation.
For a split twist of a bounded cocycle, `constituent_semisimple` restricts
`adjointLift_semisimple` to the invariant subspace for each `g` with
`η g = 1`. This includes the entire complex Weil group in the complex case
and its image inside the real Weil group in the real case.

`moveMatrix_lie_iff` tests the Lie algebra equation after multiplying on
both sides by the invertible change of coordinates. Restricting first to
the Lie algebra and then by `moveMatrix_supported` gives the linear
equivalence `moveFibre`. Two representations use this same equivalence.

* `moveConstituent` intertwines the actual Weil actions by
  `Parameter.transport_adjoint`. `moveConstituentPair` also intertwines the
  monodromy operators, which vanish on both sides.
* `moveDiagram` intertwines the pinned actions. On the kernel of `η` both
  act as the identity. Elsewhere `moveMatrix_diagram` uses the differential
  of the diagram automorphism and `dualLift_fixed`.

These statements compare the original weight spaces. They do not require
compatible choices of triangularizing elements at individual Weil elements.

## Even orthogonal groups

For an odd number of flips `dualLift_outer` gives determinant `-1` and the
factorization into the lift of `connectedPart` times `middleUnit` on the
right, by the pinned matrix factorization. `moveMatrix_swapLast` identifies
conjugation by that middle exchange with the diagram involution.
`Parameter.transport_swapLast` applies this to cocycles whenever the
corresponding Levis are related by `swapLast`. For an extended source Levi,
`moveMatrix_outer` uses the extra last-axis condition in `FullRelative` to
commute the lift past the outer action, including in the split case. The
general constituent equivalences only require `Relative`.
