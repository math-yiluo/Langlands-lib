# Polarization on the dual isocrystal

For the frame operator $F$ of a rational form, `frameOperator_adjoint` transports an adjoint identity by contravariant pullback and the naturality of the extended Weil lift. `frameOperator_similitude` uses the same naturality for a rational pullback identity. If $T$ denotes pullback by the similitude and $q$ its multiplier, it gives
$$
T(F(\ell\circ T))=q F(\ell).
$$
`frameOperator_bijective` uses an integral polarization representing a positive multiple of the rational form. This is an isogeny, hence induces an isomorphism on rational realizations. Canceling the nonzero multiple and composing with the duality isomorphism proves bijectivity.

`AlternatingFrame` means that $\ell(F(\ell))$ vanishes for every rational functional. `alternatingFrame_of_integral` reduces this condition to the corresponding evaluation on the integral Dieudonné module for a numerator of the polarization. It clears a denominator on the functional and cancels both scalar factors. The integral vanishing is a hypothesis of this reduction.
