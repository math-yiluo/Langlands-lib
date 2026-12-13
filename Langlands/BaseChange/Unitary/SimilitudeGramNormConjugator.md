# Similitude conjugators for an ordered norm

A twisted Gram witness has an algebra conjugator $W$ and a Gram parameter $d$. When the tensor norm is surjective, choose a centralizer unit $u$ of norm $d$. Its left Gram equals that of $W$, so $u^{-1}W$ has Gram one. Pairing with multiplier one gives the similitude conjugator in `exists_normConjugator`, using the witness's multiplier equation.

For any such conjugator $c$, the unit $Wc^{-1}$ lies in the centralizer of the prescribed norm parameter. This centralizer comes from a commutative algebra, so the ratio commutes with every centralizer unit. The lemma `transport_iff` therefore permits either choice in the transport equation for the local stabilizer invariant.

`tensorNormUnits_surjective_of_algClosed` applies the pushout norm splitting theorem using the given map from the algebraically closed field, followed by the right tensor inclusion. This applies both to the field and to its tensor product with the cyclic extension.
