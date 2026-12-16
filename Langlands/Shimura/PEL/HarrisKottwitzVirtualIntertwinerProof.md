# Rational comparison by specialization of the away frame

`VirtualReference.exists_intertwiner` proves `VirtualReferenceIntertwinerStatement`.
Let $\gamma$ denote the away entry and $\delta$ the Frobenius in the
frame of the second datum. Choose $u$ with $u\delta=\gamma u$ by
`right_conjugator`. Compose the inverse of the frame supplied by
`VirtualReference.tate_match` with right multiplication by $u$ and the
second frame. The displayed equality gives Frobenius equivariance, and
associativity gives equivariance for the left action of $A$.

For any place away from $p$, the corresponding coordinate idempotent
projects onto that factor. Two vectors have the same evaluation precisely
when their projections agree, by extensionality in the restricted product.
An adelic linear equivalence preserves and reflects this equality.
Surjectivity of evaluation therefore gives a bijective map of local Tate
spaces. To verify local linearity, lift a scalar to an adele supported
at the chosen place and use semilinearity of evaluation.

Choose a prime greater than $p$. Evaluation there commutes with rational
endomorphisms, so the local equivalence still intertwines both actions.
`VirtualDatum.exists_intertwiner_of_tate` in `HarrisKottwitzVirtualTateHomProof`
then gives the rational isomorphism, without any change of period.
