# Proof of the pairing calculation for a doubled character

`binaryPairing` proves `BinaryPairingStatement`. In the component quotient
the generators agree because the blocks are isomorphic. The determinant
kills the all-ones vector since the total dimension is two. Its parity
character takes value $-1$ at either generator. This character and the
trivial character exhaust the dual by `GoodFamily.addChar_ext` and
`GoodFamily.addChar_sign`.

Use `binaryDouble` to obtain the two distinct extension classes. Index the
packet by a universe lift of `Bool`, assign the two component characters,
and permute the labels according to the specified normalization sign. The
second part of `binaryDouble` then gives the signed splitting.

For the converse take a nonzero weight vector $v$. Invariance of the
character shows that $\pi(\epsilon)v$ has the same weight. If their sum
is nonzero it gives an eigenvector for $+1$. If the sum vanishes then $v$
itself is an eigenvector for $-1$. The map taking a line coordinate to
that scalar times the eigenvector intertwines $U$ and $\epsilon$, hence
the whole group. This nonzero intertwiner between irreducibles identifies
the label with the corresponding extension class.

Thus distinct labels give an injection of occurrences into the two signs.
The bijective pairing makes this a bijection. Comparing it with the
bijection supplied by the pairing yields a common sign, since any
permutation of two signs is multiplication by the image of $+1$.
`binaryDouble` applies with the original occurrence indexing. Finally,
for a unitary weight the scalar form twists to an invariant positive form
on the character. The finite-index coinduced form pulls back along the
inclusions into smooth induction followed by the inclusion into all
covariant functions. The splitting retractions give the required
injectivity.
