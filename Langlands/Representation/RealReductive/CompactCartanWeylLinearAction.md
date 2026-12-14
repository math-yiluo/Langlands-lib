# The compact Weyl quotient on the Cartan and its weights

For a compact Cartan, `compactWeylOnCartan` is the action of the normalizer
on the real Cartan Lie algebra descended to the Weyl quotient. An element in
the kernel of conjugation on the Cartan subgroup commutes with every
one-parameter subgroup from the Cartan. Differentiating this commutation
shows that its adjoint action fixes every vector in the Cartan. This proves
the kernel inclusion needed for descent.

The inverse pullback `compactWeylOnWeights` acts on complex-valued real-linear
forms. `compactWeylOnWeights_mk` identifies it with `weylAct` on any
representative and `compactWeylOnWeights_mk_apply` with transport by Cartan
conjugation.

For a connected group, `compactWeylSign` gives the determinant of the real
Cartan action as a multiplicative map to the integers. Finiteness of the
compact Weyl group makes a positive power of each determinant equal to one,
so its absolute value is one. The integer choice of sign thus casts back to
the determinant, and injectivity of this cast gives multiplicativity. The
lemma `compactWeylSign_mk` identifies the result with the determinant of the
restricted adjoint action as used in the Blattner spectrum.
