# Pasting of exchanges between different specialization units

Given three adjunctions \(j_i\dashv r_i\), one can compare the unit maps in adjacent
categories by squares of left adjoints and their mates. `mateEquiv_app_paste_along` and its
converse express pasting of the squares and their mates with comparison morphisms on the
composite functors. `unitExchangeSnd_paste_along` then pastes the commutations with the targets
of the units. Its proof uses the mate pasting formula, the inverse pasting formula for the
left adjoint isomorphisms, and naturality. These are formal extensions of the single-adjunction
calculation in `UnitExchangePaste`.
