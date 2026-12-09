# Regular Lie algebra elements in Cartan subalgebras

`cartanRegularElements` records the elements of a Cartan subalgebra whose
generalized zero eigenspace for the adjoint action is that subalgebra.
Every Cartan subalgebra has such an element. This is a Lie algebra form of
the choice of a generic element in a Cartan, as in Wallach, *Real Reductive
Groups I* (1988), §2.3, pp. 56–57.

The proof minimizes the dimension of an Engel subalgebra among the
elements of the Cartan. The minimizing subalgebra is contained in the
Engel subalgebra of every element of the Cartan by
`LieAlgebra.engel_isBot_of_isMin`. Their intersection is the zero
generalized weight space of the Cartan, which equals the Cartan itself.
Conversely, abelianness puts the Cartan in each Engel subalgebra.

Abelianness then identifies the ordinary adjoint kernel at such an element
with the Cartan too. A vector in the intersection of the adjoint range and
kernel is the image of a vector killed by the square of the adjoint, hence
of a vector in its kernel. The intersection is zero, so rank-nullity
makes the range and the Cartan complementary.
