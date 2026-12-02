# Pasting of exchanges of units

`mateEquiv_app_paste` computes a composite of two exchanges across a
fixed adjunction `j ⊣ r`. If the square `c₃` is the composite of the
squares `c₂` and `c₁` via comparisons `ut` and `ug`, then its mate is
the corresponding composite of their mates. Expanding the mate into
a unit, the original square and a counit reduces the equation to the
pasting hypothesis, naturality and a triangle identity.

`unitExchangeSnd_paste` applies that identity to the second components
of the exchanges of whiskered units. It combines pasting of the mates
with pasting of the comparisons `a` on the first vertices and with the
inverse form of the pasting law for the isomorphisms `c`. This supplies
the second-vertex hypothesis for the composition of mapping-cone
exchanges in `Langlands.CategoryTheory.DerivedConeExchange`.
