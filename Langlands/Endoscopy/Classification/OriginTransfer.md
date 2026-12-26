# Unitarity by residual comparison at the Arthur element

The full-group distribution, shift and induction order come from
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10. The special
comparison here is derived from the formulas of `ResidualInduction` and the
unitarity criterion in `IdentityUnitaryProof`.

## The required transfer

Let $p$ remove a general linear part from $x$ and write $z$ for the Arthur
element of its residual parameter. `ProperInduction.OriginTests` compares
only the endoscopic data at $z$ and its padded representative. For each
ambient test supported on the identity component choose linked finite
families of tensors matching that test and its contracted test respectively.
The factor comparison may depend on this test. When the size differs from
one, even for the empty family, both matching-sum character relations are
required. For size one `OriginTests.unsigned` takes ordinary ECR2 at the two
specified representatives. `TransferTests.origin` gives the required data
from comparison at all residual representatives.

The padded representative has zero determinant by alignment, so the chosen
test has the required support. The component condition on the constant term
implies the same for the contraction. The two character relations now give
equal distribution values by termwise comparison of the linked factors.
The shift identity identifies the image of the padded representative with
the ambient Arthur class in the quotient. This suffices to identify the
ambient value with `arthurTrace`. Applying `weighted_contract` at zero
removes all residual character weights and gives

$$[H:H^\circ] \,\mathrm{arthurTrace}_x(f)
  = \sum_j \mathrm{realize}(I(\pi_j))(f),$$

where $H$ is the ambient group, $j$ ranges over residual packet occurrences
and $I$ is the formal induction matrix. The index on the left is the one
specified by the table in positive degree, which follows from strict descent.

## From induced forms to packet forms

`Unmarked.realize_mem` pulls invariant positive forms on the inductions
back along the inclusions of their irreducible direct summands. The matrix
identity then writes each column character on identity tests as a sum in
`UnitarySpan`. Summing, cancelling the nonzero index and applying
`arthurTrace_mem_iff` proves `OriginTests.unitary`. This argument allows
repeated occurrences and uses neither a determinant-twist comparison nor a
labelling of summands by target occurrences. Matching data, the character
relations, the unmarked decompositions and the induced forms remain inputs.
