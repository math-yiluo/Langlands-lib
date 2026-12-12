# Rational Tate comparison over a finite field

`AbelianScheme.HasRationalTateFrobeniusRange` identifies the image
of the scalar-extended rational Tate map on the Hom space with
the intertwiners of the two genuine Frobenius endomorphisms.
`hasRationalTateFrobeniusRange` proves this at every prime invertible
in the finite field. The map is injective by
`extendRationalTateHomMap_injective_of_finiteField`.

Genuine Frobenius is natural on abelian homomorphisms, and the
intertwining relation extends by linearity. For surjectivity, a
rational Frobenius intertwiner is a sum of scalar extensions of
integral Galois-equivariant Tate maps. The integral Tate comparison
expresses each of those maps as a sum of tensors of actual
homomorphisms. The geometric comparison of the Tate modules
identifies each such tensor with the corresponding rational
Tate map. The integral comparison and scalar extension preserve
the Hom rank, so the scalar-extended map has zero kernel.

The integral comparison comes from Tate, *Endomorphisms of abelian
varieties over finite fields*, §1, p. 134. Its rational
Frobenius-intertwiner form is used in Kottwitz, *Points on some
Shimura varieties over finite fields*, §10, Lemma 10.7, p. 406.
[Tate](https://doi.org/10.1007/BF01404549)
[Kottwitz](https://doi.org/10.2307/2152772)
