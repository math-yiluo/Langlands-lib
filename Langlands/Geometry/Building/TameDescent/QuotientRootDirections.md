# Quotient roots and directions fixed by an integral model

The setting is a Henselian discrete valuation ring `R` with perfect residue
field and fraction field `K`, and an integer-valuation building datum `B` for
a `K`-group `H`. A relative component model `D` of `H` is given. Its neutral
integral points fix pointwise the image `g · Ω` of a subset `Ω` of the
apartment under the translated chart `B.translatedApartmentMap g`. An
integral torus `T` of `D` is split and has generic fibre the chart torus
`B.i ≫ Int(g)`. A reductive quotient `Q` of the special fibre of the neutral
model is also given.

`exists_rootForm_eq_zero_of_quotientRoot` takes a character `a` of `B.S`
whose specialization is a relative root of `T_κ → Q`. It shows that `a` is a
relative root of `B.i` and that its root form vanishes on `z - x` for all
`x, z ∈ Ω`. The proof lifts the quotient root to a generic root of the
conjugated torus and transports it back to `B.i`. It then takes an integral
point in the root group whose reduction lies outside the doubled root group,
so its reductive reduction is nontrivial. By
`integral_oppositeFactors_of_not_mem_positivePoints`, its opposite factors are
integral. Their product with the root-group point is the rank-one reflection,
an integral point of the neutral model. This point fixes `g · Ω`, so every
point of `Ω` lies on the reflection's fixed hyperplane. The root form,
which is the linear part of the reflection functional, kills differences of
points of `Ω`.

`latticePairing_specialization_eq_zero_of_step` takes `x ∈ Ω`, a cocharacter
`ν` of `B.S` and `ε > 0` with `ε · ν + x ∈ Ω`. It concludes that the
specialized cocharacter of `ν` pairs to zero with every relative root of
`T_κ → Q`. This follows from the vanishing above and from compatibility of
the lattice pairing with specialization.

The integral reflection step follows Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), Proposition 9.4.9, pp. 349–350, and the proof of
Theorem 9.4.22, pp. 355–356. Proposition 9.4.23, p. 357, gives the
corresponding statement for Bruhat–Tits group schemes: the roots of the
reductive quotient are the derivatives of the affine roots that vanish on
the subset.
