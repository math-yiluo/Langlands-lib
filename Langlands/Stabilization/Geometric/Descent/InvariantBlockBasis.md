# Assembling invariant bases by semisimple class

Arthur, *A stable trace formula I. General expansions*, §1, pp. 15–19,
and §5, pp. 73–76 and 78, uses distribution bases and transfer
coordinates in specified parts. In *A stable trace formula II. Global
descent formulas*, §1, pp. 11–16, the choice of invariant distributions
over a semisimple class takes account of the full unipotent spaces.
The following construction allows this choice to be made separately
in each ordinary semisimple class, keeping prescribed orbital integrals.

For a part \(p\) and an ordinary semisimple class \(c\),
`DistributionBasis.blockSpace` is the span in the test dual of
the original invariant vectors with these two labels. It is zero
when there are no such labels. `DistributionBasis.Block` specifies
an independent family spanning that subspace and containing every
original orbital vector of the block. `originalBlock` shows that one
may keep the original family in any block.

## Proof of the assembly

The original vectors in \(p\) form a basis of \(U_p\). Their images
in the test dual remain independent because the submodule inclusion
is injective. Splitting their index set by \(c\) therefore gives
subspaces whose sum is \(U_p\), each disjoint from the sum over
any collection of other classes. These facts concern only the spans.
Consequently the new families, taken together with their class labels
as a dependent sum, are independent and span \(U_p\).

Every form in a block is supported over its semisimple class.
`GeometricTests.supportedOver_span` proves this by induction on
the span, taking the union of the two finite collections of orbits
for an addition. The class of a new vector belongs to \(p\), since
otherwise its block would be zero, contrary to independence.

`Block.assemble` takes this basis in every part and leaves the
endoscopic basis, test space and stably null subspace unchanged.
For an orbital class choose the index of its original form in the
corresponding block. If two chosen indices agree, the original
indices lie in the same part and have equal forms. Independence in
that part and the original orbital embedding give equality of the
orbital classes. The orbital support bound follows from equality of
the forms. `assemble_orbital` and `assemble_range` give the resulting
orbital vectors and the exact range of each assembled block.
