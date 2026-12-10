# Regular Harris centralizer covolumes

`regularCentralizerCovolume` proves both parts of
`RegularCentralizerCovolumeStatement`. For the comparison inside a stable
class, rational conjugation intertwines the centralizer involutions because
the regular centralizer algebra is commutative. Its scalar extension acts
on the finite centralizer by the given finite adelic conjugation. The
real factors have the same normalized trace density after transport,
since the trace multiplicity and the dimension of the skew subspace are
preserved by the centralizer algebra isomorphism. The transported product
measure thus gives the same compatible counting quotient measure.

`regularCentralizerCovolume_factor` transports the counting-normalized
adelic quotient measure to the product slice of the centralizer algebra.
The real slice of a regular elliptic rational element is compact.
The product factorization theorem then multiplies the finite quotient mass
by the real Haar mass, which the slice isomorphism preserves.

These centralizer measure identities are used to compare the
geometric sum in Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §§4–5,
with the finite covolumes in *Points on some Shimura varieties over
finite fields*, J. Amer. Math. Soc. 5 (1992), §19.
