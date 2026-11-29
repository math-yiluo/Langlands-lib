# The whole-group parabolic spectrum

`Langlands.Global.groupParabolicSpectrum` proves `Langlands.Global.GroupParabolicSpectrumStatement`.
For a presented standard parabolic `p : P ⟶ G` that is an isomorphism, this gives
`parabolicSpectrum hK rho hsmooth hcalc iU l r hA hT = discreteSpectrum F G hG`
in the canonical complex \(L^2([G])\), with \([G] = A_G G(F) \backslash G(\mathbb A_F)\).
[Statement](AdelicSpectralDecompositionReduction.md#groupparabolicspectrumstatement)

The Lean proof applies `groupParabolicSpectrum_of_reduction` with
`squareIntegrableFormFiniteProjection` and `irreducibleSubrepresentationFormSpectrum`.
For each generator of `squareIntegrableFormSpectrum`, the first theorem gives one
finite-dimensional subspace containing its orthogonal projections onto all closed invariant
subspaces. The Hilbert space criterion `mem_discretePart_of_starProjection_mem` then puts that
generator in the discrete part, which is closed. The second theorem puts every irreducible
subrepresentation of the canonical right regular action in the closed form span. Taking
their closed span gives the reverse inclusion. [Reduction](AdelicGroupDiscreteSpectrumReduction.md),
[finite projections](SquareIntegrableFormFiniteProjectionProof.md),
[irreducible subrepresentations](AdelicIrreducibleSubrepresentationFormSpectrumProof.md)

The reduction uses `parabolicSpectrum_eq_squareIntegrableFormSpectrum_of_isIso` to
identify the whole-group wave packet space with this closed form span. For `IsIso p`
the relative parameter space is zero, the spectral integral evaluates at zero, and
the Eisenstein series there is the inducing form. The two closed spans therefore
have the same generators. [Whole-group packet comparison](AdelicGroupParabolicSpectrumReduction.md)

## Provenance

Getz–Hahn, *An Introduction to Automorphic Representations* (2024), §10.5,
pp. 281–282 (PDF pp. 293–294), gives the identity \(L^2_G([G]) = L^2_{\mathrm{disc}}([G])\)
at the zero relative parameter space. Their definition of the discrete spectrum is
§9.1, (9.6), p. 242 (PDF p. 254). The Lean proof identifies the packet construction
with the closed span of the square-integrable form classes and uses the two
inclusions above to reach the representation-theoretic discrete part. The book is
registered as `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
