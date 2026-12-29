# From the paired mixed Levi operator to the generic constituent

`Langlands.Endoscopy.Tempered.mixedGenericAction` proves `MixedGenericActionStatement`.
This is a conditional comparison for the restriction in AGIKMS, Appendix D.2,
and the generic constituent argument of D.2.1. The hypotheses on the product
test, determinant transport, residual packet and Jacquet normalization remain
in force. In particular, the GL input is an operator on the whole product.

## Naturality on the connected Levi

Equal support indices have equal labels and hence equal pairings by hypothesis.
Consequently `mixedLeviAction` identifies the extension on each occurrence
with the tensor of the GL operator and the residual shift multiplied by its
pairing sign. Moving this scalar into the second factor makes the residual
operator exactly the one in `ResidualNatural`. The auxiliary theorem
`mixedGenericActionOfNatural` takes this naturality directly, so it can
also be used when the residual group of points is trivial. For the stated
component hypotheses `mixedGenericAction` supplies the naturality by
`residualNaturality`.

To see why this comparison works for **all** intertwiners after restriction,
fix a vector in the right factor of the domain and contract the right factor
of the target against an arbitrary linear form. The resulting map is a GL
endomorphism. The GL tensor is irreducible by `FiniteTensor.isIrreducible_external`
and admissible, so Schur's lemma makes this endomorphism scalar. It commutes
with the GL operator. Interchanging the two factors gives the same argument
with a residual intertwiner, to which residual naturality applies. Contractions
separate tensors, and composing the two identities gives the desired commutation
on the tensor product. This argument also applies between distinct occurrences.

## Restriction and Whittaker forms

The extension from the inverse pullback can also be viewed as a map to the
forward pullback by evaluating its intertwining identity at the image of each
group element. Its underlying linear map is unchanged. `leviOccurrenceDescent`
then gives an operator on each tagged connected model that commutes with every
embedding. For each full occurrence its trace on the test extended by zero from
the connected subgroup is the sum over the specified splitting, with each
summand counted separately. This equality precedes any packet averaging.

`mixedGenericActionFromOperators` takes the operator formula and invariance
on subgroups containing representatives of the two character axes. It
transports the inducing character along the injective map to the full Levi.
The two axis hypotheses pass to the image under that map. In
`mixedGenericActionOfNatural`, the functional criterion of `mixedLeviAction`
proves the required invariance by testing the GL functional along the first
axis. This separates the descent argument from the particular residual
genericity criterion. On a connected model a Whittaker form
extends by composition with a projection onto the model. Evaluating its
invariance on the corresponding inclusion and cancelling the retraction
proves invariance on the model itself.

Finally `jacquetValue_comp_map` compares the Jacquet forms using that fixed
inducing form. The Whittaker equation and `selfMapFixesGeneric` give the action
on generic constituents. Under the additional uniqueness and admissibility
hypotheses, `genericCoefficient` computes the scalar on each diagonal block
of the given splitting. It gives the trace expansion, the unique generic
occurrence and its coefficient one. No independent scalar normalization on that occurrence is assumed.
