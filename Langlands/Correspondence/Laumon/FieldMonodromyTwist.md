# A lisse line realizes a character twist on field monodromy

Let `K` be a field and `Ω` a specified separable closure in the same
universe. For lisse sheaves `G` and `H` on `Spec K`,
`fieldLisseTensor ℓ G H` is their tensor product. Suppose the
geometric stalk of `H` has dimension one and its Galois action is
scalar through `χ : (Ω ≃ₐ[K] Ω) →* (PadicAlgCl ℓ)ˣ`.
`fieldMonodromyTensorLineEquiv` identifies the actual monodromy
representation of this tensor product with the scalar twist of the
monodromy of `G` by `χ`.

The proof inverts the geometric-stalk tensor comparison, which
intertwines monodromy with the tensor product action. A linear
identification of the one-dimensional stalk with `PadicAlgCl ℓ`
then takes the tensor product to the original first stalk.
The scalar action of `χ` on the second factor gives the twisted
action there. `simple_fieldLisseTensor_iff` applies the identification
of simple lisse sheaves with irreducible monodromy and the
subrepresentation order isomorphism for scalar twists.

Laumon (1987), `laumon-1987-fourier-weil`, (2.1.2.1), p. 152,
uses the geometric fiber functor for the sheaf interpretation and
(2.1.5), p. 154, identifies unramified modules by trivial inertia
action. Henniart (1988), `henniart-1988-numerical`, §4.3, p. 510,
uses unramified twists in the numerical Fourier comparison.
The tensor comparison applies to any lisse line with the stated
monodromy, including an unramified line.
