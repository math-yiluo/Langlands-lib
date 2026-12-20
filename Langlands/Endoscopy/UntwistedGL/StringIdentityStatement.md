# Normalization on the standard modules of the inducing Levi

`StringIdentityStatement` specializes the two block identities to the
data of [AGIKMS, Theorem 3.5.1, p. 78](https://arxiv.org/abs/2410.13504v3)
over a nonarchimedean field. The centered strings and the two orders
are those of §§3.3–3.4. The result is conditional on
`EqualExponentStatement` and `CoTemperedRowsStatement`. It supplies the
normalized identifications and the hypotheses concerning the standard
modules and their images.

For irreducible tempered blocks, `CommonShiftIdentity` starts with any
permutation preserving the shape and block isomorphism classes. The
primed blocks record the permuted family on the original shape. A
single choice of block maps fixes a nonzero inducing Whittaker
functional and gives the operator identity for every common complex
shift. The permutation may move copies past other representations.

For `StringIdentity`, a string of degree $d$ on a discrete series has
weights $(d-1)/2,(d-3)/2,\ldots,(1-d)/2$. Inside each outer block,
equal weights are grouped into tempered representations. A stabilizing
permutation preserves the row shapes, exponents and isomorphism classes
of these tempered representations (`StabilizesRows`). This condition
records stabilization at the level of the standard data. The theorem
uses the image realization of the co-tempered blocks, obtained by
reversing each row. The relation to products of Speh representations
is given by `TwistedGL.StringProjectionStatement`.

Regular normalized presentations of the row reversals exist. For any
such choice the images are unitary row quotients. For each stabilizing
permutation, transport the presentations and choose block maps $e$
between the weight spaces. The assertion requires the same $e$ to give
both of the following normalizations.

* On the tensor of the original row standard modules, the permutation
  followed by the induced maps `productEquiv` fixes a nonzero Whittaker
  functional (`StandardNormalized`).
* In the order of decreasing exponent across all rows, the corresponding
  permutation and reordered maps fix a nonzero inducing Whittaker
  functional.

The maps on the row standards descend uniquely to block equivalences
$b$ on the images. For this descent the normalized operator $R$ at
outer parameter zero exists uniquely and $I(b)R=1$ on the actual
induction. The operator uses the given additive character and self-dual
measure in `BlockIdentity`. No Whittaker functional on a nongeneric
quotient is required.
