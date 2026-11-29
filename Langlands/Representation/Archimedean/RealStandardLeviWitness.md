# A nonzero real Levi pairing on the standard quotient

Take an ordered decomposition of a real standard list into classes of tied real exponents. For each proper compact- and Lie-stable submodule, `realStandardLeviWitness` provides a compact-finite inverse principal series vector annihilating that submodule and a standard vector with nonzero averaged Levi pairing. The class decomposition may include empty classes.

The twisted class standards are irreducible by `RealTieClasses.irreducible_cl` and the tempered irreducibility theorem. `RealLeviWitness.exists_witness` supplies classwise test vectors and a standard vector whose pairing is nonzero when the inverse-series test has their product coefficients. `RealLeviDensity.exists_density` realizes those coefficients by an element of the compact integral annihilator of the given submodule. The strict inequalities between classes and the equality within each class include the empty-class case by their membership quantifiers.
