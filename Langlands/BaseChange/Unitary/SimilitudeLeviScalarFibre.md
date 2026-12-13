# The scalar norm fibre

`AtMostOneTwistedClass` means that any two members of a set are twisted conjugate. Such a set admits representatives, using an empty list or one chosen element. `AtMostOneTwistedClass.eq_value` computes a `HasOrbitalSum` from normalized orbit measures evaluating to a common value, provided this value is zero for an empty set. Assemble the orbit measures pointwise. For a nonempty set, coverage and distinctness make the representative index type a singleton.

For the units of the cyclic algebra, the scalar matrix identification in rank one respects the generator and extension of scalars. The cyclic matrix norm is therefore the extension of the scalar norm by `orderedNorm_generatorUnits`. A scalar matrix is a norm exactly when the corresponding scalar norm fibre is nonempty, since conjugation in rank one is trivial. Applying the conjugacy assertion of the Library's `cyclicNormLemma` to two upper elements with equal scalar norm proves `scalarNormFibre_single`.
