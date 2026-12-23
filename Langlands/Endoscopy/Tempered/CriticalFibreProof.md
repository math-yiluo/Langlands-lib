# Identifying the invariant and discrete terms

`criticalFibre` gets nonnegativity of the radius from `HeckeCorollaryStatement` and the counted spectrum from the resolution at `g`. Apply `HeckeFibreStatement` at `J.stage g`. The class expansion supplied there and `G.invariant` expand the same level parts at this radius, so uniqueness in `HeckeDescentStatement` identifies them.

Specialize at the transfer `G.T` and the parameter `φ`. At the level carrying a symmetric test the invariant value is the value of `P.form` by the equality of class expansions. The trace description of the main form gives the discrete term on that very test. Subtracting gives the proper remainder by the level formula, hence the first grouped expansion.

For the second expansion use `Specializes.level` on the matching family. Subtracting the stable remainder amounts to subtracting the stable component and adding back the prediction. The second regrouping now applies. Feed both grouped expansions to `FibreComparisonStatement` with the indicated descent to obtain the comparison.
