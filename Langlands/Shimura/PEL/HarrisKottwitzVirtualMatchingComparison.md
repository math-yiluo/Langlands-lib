# Matching the comparison on the quadratic field

`matchingComparison θ τ` is an isomorphism from the complex numbers to the
algebraic closure of the p-adics agreeing with the given embedding `θ` on the
image of the quadratic field under `τ`. It is the inverse of the extension
provided by `exists_padicAlgClComplexEquiv_extending`. This choice lets a CM
model use a field isomorphism even when the virtual cocharacter was specified
using only a ring homomorphism.

The condition that Frobenius fixes `τ` can be tested on each element of its
image under the comparison. Hence it is unchanged. For the same Witt closure,
the two quadratic embeddings agree after passage to the algebraic closure by
`embedding_spec`, so agree already in the fraction field. Thus their field
orders coincide. `WittQuadratic.returnedParity_matching` applies the returned
field order theorem in the original chart and transports these two facts.

`VirtualReference.exists_normComparison` starts with a paired frame for the
supplied reference. It extends the periodic embedding to a Witt closure, uses
unramifiedness to choose the quadratic comparison, and obtains the returned
parities as above. The diagonal image gives the CM field action. The matching
comparison gives a CM model and the Witt closure induces a residue map on its
trait. With the resulting diagonal isogeny, `exists_cmNormComparison` produces
an away frame for a change `b₀` and the equivalence relating the parity of `b`
at p to those of `b₀` at p and at infinity, under the geometric period index
hypothesis. This is an internal assembly of the local norm comparison for the
regular virtual correction.
