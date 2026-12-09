# Additive Jordan decomposition in the ambient algebra

`ambientJordanSemisimplePart` takes the semisimple part of a left
multiplication operator and evaluates it at the identity of the algebra.
The semisimple part is polynomial in the given element. The difference
between the element and its semisimple part is nilpotent. This is the
additive Jordan decomposition relevant to the Cartan structure in
Wallach, *Real Reductive Groups I* (1988), §2.3, pp. 56–57.

The commutator action carries the ambient Jordan decomposition into the
Jordan decomposition of the adjoint endomorphism. Left and right
multiplication commute, and a squarefree polynomial annihilating the
semisimple left multiplication annihilates the corresponding right
multiplication. Functoriality therefore shows that the commutator with
the nilpotent part preserves the Lie algebra.

To see that the nilpotent part belongs to the Lie algebra, decompose it
relative to the positive trace form into a vector in the Lie algebra
and a vector in its orthogonal complement. The complement is stable
under commutators with the Lie algebra, since the adjoint of the
commutator by \(X\) is the commutator by \(X^\dagger\). The orthogonal
component thus commutes with the Lie algebra. It pairs to zero with the
nilpotent part in the trace form, since the nilpotent part is polynomial
in the original Lie algebra element. It also pairs to zero with the
component in the Lie algebra, so positivity forces it to vanish.

If the original element lies in a Cartan subalgebra, its nilpotent part
centralizes that Cartan by polynomiality. Self-normalization places it
in the Cartan, where `eq_zero_of_isNilpotent_mem_cartan` shows it vanishes.
