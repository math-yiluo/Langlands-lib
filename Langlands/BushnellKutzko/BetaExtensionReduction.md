# Reduction of beta-extension existence and classification

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, Annals of Mathematics Studies 129 (1993), Theorem (5.2.2)(i)–(ii),
printed pp. 166–175 (PDF pp. 178–187). The group and intertwining inputs use
(3.1.14)–(3.1.15), printed p. 95 (PDF p. 107), (5.1.8), printed p. 160
(PDF p. 172), and (1.6.1), printed p. 47 (PDF p. 59). The retained source
`bushnell-kutzko-1993-admissible-dual-gln` has SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.

`betaExtension_of_structural_inputs` derives the exact
`BetaExtensionStatement` with independent carrier universes. Its inputs are
`SimpleStratumGroupPropertiesStatement`, `HeisenbergIntertwiningDimensionStatement`
and `BetaExtensionNonscalarExistenceStatement`. The last proposition gives
existence when the generated field is nonscalar. The scalar existence clause uses `betaExtension_exists_of_scalar`.
`betaExtension_of_dimension_and_nonscalar` supplies the first input by
`simpleStratumGroupProperties`, leaving the Heisenberg dimension formula and
nonscalar existence.

The literal group intersections identify `J^1` with `J ∩ U^1(𝔄)`. The
lattice-chain stabilizer normalizes `U^1(𝔄)`, so `J^1` is normal in `J`.
The relative unit product gives `J = U(𝔅_β) J^1` when `β` is nonscalar.
For a scalar, every unit in the chain order centralizes `β`, so the same
factorization follows with trivial `J^1` factor. The relative units at
depth one lie in `J^1` by the centralizer summand in the defining lattice.

Given a beta extension, `betaExtension_iff_intertwined_character_twist`
identifies every other beta extension with a twist by a character trivial
on `J^1` and intertwined by `B_β^×`. It uses the dimension formula on
centralizer units. `determinantCondition_of_centralizerIntertwining` applies the
residue determinant criterion over the parameter field and supplies the
residue character required by the statement. Conversely, comparing the relative
determinants on `U(𝔅_β)` gives intertwining of the restricted character.
The relative double-coset theorem and the product factorization extend
this agreement to the full intertwining intersection of `J`.
