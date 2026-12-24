# The two-block inducing representation across universes

`Langlands.Aubert.ActualCutComplex.liftedBinaryInput` lifts the indexed Levi tensor of two smooth matrix representations to the carrier universe used by the rational point functors. For positive block sizes the tensor has finite length when both factors do, by the finite length result for exterior products applied to the two-element family. `liftedBinaryInput_finite` then uses invariance under universe lift.

`leviTensorEquiv` evaluates `binaryLeviTensorPullbackIso` at the image of a Levi element under the two-block splitting. Cancelling the inverse shows that the action on the original Levi is the action on the ordinary tensor pulled back along the splitting. `liftedBinaryInputEquiv` first undoes the universe lift.

`matrixInductionEquiv` transports sections pointwise along an equivalence of Levi representations after inflation and twisting by the half character. Applying it to the inverse lift and composing with the inverse two-block induction isomorphism gives `liftedBinaryInductionEquiv` to the binary normalized product. These are internal changes of carrier for the comparison of matrix and rational cut complexes.
