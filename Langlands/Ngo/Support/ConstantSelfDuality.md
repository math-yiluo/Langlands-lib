# Purity from normalized self-duality

Ngô assumes in Theorem 7.2.1, Proposition 7.2.2 and Theorem 7.3.1
(*Le lemme fondamental pour les algèbres de Lie*, printed pp. 113–115)
that the constant sheaf on the source is self-dual and hence pure.
`ConstantSelfDualityStatement` makes this implication precise over the
finite field.

Fix a separated finite type scheme `M` over a finite field with
characteristic different from `ℓ`. Write `C` for the constant rank-one
Weil sheaf. `ConstantSelfDual ℓ M N` requires a Weil isomorphism

$$
\mathbb D_M C \simeq (C^\vee\otimes C(N))[2N].
$$

The dual on the right is the lisse dual of the constant line. Keeping
this line in the expression agrees with the Library formula for smooth
duality. The twist uses the cyclotomic convention, so `C(N)` has
weight `-2N`. For the support application `N` is the dimension of the
source, the sum of the base and relative dimensions.

Smoothness of pure dimension `N` implies this self-duality. For any
`M` satisfying the displayed isomorphism, the unshifted tensor unit on
`M` has arithmetic weight zero for every choice of coefficient
embedding into the complex numbers. This second assertion also applies
when `M` is singular. The isomorphism is required with its Weil
structure since the conclusion bounds arithmetic weights.
