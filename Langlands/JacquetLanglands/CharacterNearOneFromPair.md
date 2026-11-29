# The elliptic character near one for a Jacquet–Langlands pair

`CharacterNearOneFromPairStatement` concerns a nonarchimedean local field `F`, a
finite-dimensional central division algebra `D` with its `F`-module topology, and a
positive rank `n`. Given an admissible representation `π` of `GL_n(F)` and a
representation `ρ` of `Dˣ` with `IsJacquetLanglandsPair F D n π ρ`, there is a common
nonzero `HasCharacterValue` of `π` at the regular elliptic elements of a neighborhood
of `1`. The theorem `characterNearOneFromPair` proves the statement.

`exists_nhds_corresponds_mem` is the neighborhood comparison used in the proof. For
any neighborhood `U` of `1` in `Dˣ`, it gives a neighborhood of `1` in `GL_n(F)` such
that every division-algebra unit corresponding to an element of that neighborhood is
in `U`. Inversion is continuous off zero, so the unit-group topology on `Dˣ` is
induced from `D`. The norm from `localDivisionNormedRing` also induces the module
topology on `D`, by finite-dimensionality. For matching `g` and `d`,
`reducedCharpoly_eval` and `Matrix.eval_charpoly` identify the reduced norm of `1 - d`
with `det(1 - g)`. By `regularNorm_eq_reducedNorm_pow`, the norm of `1 - d` raised
to `[D : F]` equals `|det(1 - g)|` raised to the reduced degree of `D`. An ambient ball
around `1` can be chosen with preimage in `U`. The determinant is continuous and vanishes
at `g = 1` in positive rank, so shrinking the split-side neighborhood forces `d` into
that preimage.

`irreducibleDivisionUnitsFiniteDimensional` gives a finite basis for `ρ`. Smoothness
makes the stabilizers of the basis vectors open, and their finite intersection gives
a neighborhood on which `ρ` acts as the identity. Apply `exists_nhds_corresponds_mem`
to this neighborhood. Each regular elliptic element on the split side has a match by
`regularEllipticCorrespondence`. At that match the trace of `ρ` is its dimension, so
`isJacquetLanglandsPair_iff_trace` gives the character value
`(-1)^(n-1) * dim ρ` on the split side. Irreducibility makes the representation
nonzero, so its dimension and the resulting character value are nonzero.

This is the step from the character identity to constancy on the elliptic set near
the identity used in Henniart–Lemaire, *Changement de base et induction
automorphe pour GL_n en caractéristique non nulle*, II.6.7, printed p. 123.
