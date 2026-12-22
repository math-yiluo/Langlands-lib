# Ordered orbital comparisons on the residual row

`OrderedLeviStatement` is a derived criterion for `ArthurPresentation` in
the scalar argument for AGIKMS §1.10 and §6.3, Lemma 6.3.1. It also
returns `Generic.ProductECR` for every representative on the residual
parameter. It applies to any presentation, including one with several GL
blocks.

Take the ordered image and lifting statements, a trivial split endpoint,
residual ECR2 and the unpaired operator data with the specified field,
extension and additive character. `OrderedLevi.Presentation` fixes the
GL sources, involutions, lift actions, Levi factors and a residual shift
for each representative. The ordered cuts and their geometry are fixed
before varying the descended twists and signed permutation.

`Row` allows two sources of the residual packet. For a tempered row,
assume multiplicity one and, in positive even orthogonal rank, an
index-two presentation with the prescribed determinant action and shift.
For an Aubert assignment, require multiplicity one on the original
tempered row and, in the same orthogonal case, a block identification
and `SwapDeterminant.Data` with its shift. In all other cases the shift
is the identity, including at split O(0).

For each descent, permutation and representative, `Orbital` assumes the
single-cycle data and source and target orbital formulas with the same
linear combinations of products. The residual factors are the actual
ordered distributions. The full paired trace normalization on matching
tests is a hypothesis. The intended reduction uses ordered geometry to
supply the residual transfer for sums of tensors, and the packet row
to control the component. These give the inputs to the signed cycle
comparison or the split endpoint comparison. The statement does not
construct the orbital formulas or the unpaired operators.
