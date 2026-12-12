# Injectivity of the scalar-extended rational Tate map

`AbelianScheme.extendRationalTateHomMapAt_injective` proves
that the scalar-extended rational Tate Hom comparison over
any field is injective at a prime invertible in the field.
For an algebraically closed field,
`extendRationalTateHomMapAt_injective_at_identity` gives the
same result at the identity test scheme.

The proof uses the integral comparison
`AbelianScheme.homTateInjective`, which formalizes the
divisibility argument in Tate, *Endomorphisms of abelian
varieties over finite fields*, §1, Lemma 1, p. 135. Flatness
preserves the injection on passing to the prime's fraction
field. The two scalar extensions of the integral Hom group
through \(\mathbb Q\) and through \(\mathbb Z_\ell\) agree
after cancelling the intermediate tensor factors. Finite
freeness of the integral Tate modules identifies scalar
extension of the linear Hom space with the Hom space between
the rational Tate modules. [Tate](https://doi.org/10.1007/BF01404549)
