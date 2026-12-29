# Arthur's measures for quasi-split `SO_{2m+2}` under conjugation by Tits lifts

The module proves `EvenOrthogonalArthurMeasureTransportStatement`
(`Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasureStatement`) as
`evenOrthogonalArthurMeasureTransport`. Let `G = EvenOrthogonal.MatrixModel.points m d` be the
matrix model of quasi-split `SO_{2m+2}` over a p-adic field `F`, with standard parabolics
`std e = EvenOrthogonal.MatrixModel.standardParabolic F e`. Let `x : Lift (std s) (std t)` be a
Weyl lift whose representative `x̃`, read in the split coordinates
`ClassicalTits.Even.frame m d r hr` of a square root `r` of `d` in a field `K ⊇ F`, is the Tits
matrix `ClassicalTits.matrix .even K a` of a signed permutation `a`. Fix an additive
Haar measure `μF` self-dual for the given unitary additive character of `F`.
Let `x` carry `Q, Q'` to
`R, R'`, where `Q, Q'` lie in `parabolicsWithLevi std (std s).M`. Then for functions `Φ` and
`Φ'` on the two quotients with values in `[0, ∞]` and `Φ([y]) = Φ'([x̃ y x̃⁻¹])`
for every `y ∈ Q'.N`, the lower integral of `Φ` against
`evenOrthogonalArthurMeasure F m d μF Q Q'` equals the integral of `Φ'` against
`evenOrthogonalArthurMeasure F m d μF R R'`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82, specifies the measure on
the quotient (2.3.7) using the top form determined by the Chevalley basis of the standard
splitting and the self-dual Haar measure on `F`. Here the transport identity is derived
directly from the root coordinates and factors in `evenOrthogonalArthurMeasure`.

## Proof of `evenOrthogonalArthurMeasureTransport`

Write `W` for the matrix of `x̃`, `X_q = rootVectors m F d q` for the root vectors and
`c_q = factors m F d q` for the factors of the measure, indexed by `q ∈ roots m`. All names
below without a module are in the namespace
`Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure`.

1. `exists_rootVectors_conj_special` (module
   `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalRootConjugation`), applied to the frame
   reading of `x̃`, gives a bijection `σ` of `roots m` and units `ε_q` of `F` with
   `W X_q W⁻¹ = ε_q X_{σ q}`. It also gives the product identity
   `∏_{q ∈ S} c_q |ε_q|⁻¹ = ∏_{q ∈ S} c_{σ q}` (normalized absolute value `normalizedAbsUnits`)
   for every finite set `S` of roots that is closed under the involution `rootPairOn` when `d`
   is not a square in `F`.
2. Take `S` to be `movingRoots F (rootVectors m F d) Q.N Q'.N`, the roots of `N_{Q'}` that are not
   roots of `N_Q`. When `d` is not a square, `rootVectors m F d q` is `rootVector m d q`, and
   `exists_rot_mem_standardM` (module
   `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalMovingRoots`) gives a rotation `u` of
   the anisotropic binary plane, with matrix `rot d α β`, `α² - d β² = 1` and `β ≠ 0`, in the
   Levi factor `(std s).M`. `movingRoots_rootPair` (same module) then shows that `S` is closed
   under `rootPairOn`. So the product identity holds for `S`.
3. The pushforward of `μF` by `t ↦ ε_q t` equals `|ε_q|⁻¹ • μF`
   (`HarmonicAnalysis.padicScalarHaarScaling`). Multiplication on `F` is measurable
   for its Borel structure, so these coordinate maps and their inverses are measurable.
   The map `t ↦ cosetOf (expMat (∑ q ∈ S, t_q • X_q))` into the source quotient with
   its Borel σ-algebra is measurable by
   `measurable_cosetOf_expMat` (module
   `Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasureTransportProof`), applied to the
   closed subgroup `Q'.N`. This needs `F` second countable
   (`LocalFieldTopology.secondCountableTopology`) and `G` second countable, as a subspace of
   `GL_{2m+2}(F)` (`LocalFieldTopology.generalLinear_secondCountableTopology`).
4. The product form of the conjugation theorem,
   `ArthurMeasure.arthurMeasure_lintegral_conj_of_prod` (module
   `Langlands.Endoscopy.GenericIntertwining.ArthurMeasureScaledConjugation`), applied to `σ`,
   `ε`, the scaling of step 3, the product identity of step 2 and the hypothesis on `Φ` and
   `Φ'`, gives the equality of the integrals.

The role of closure in the nonsplit case can be seen in `EvenOrthogonalRootConjugation`.
In `root_ratio`, the source factor times the pushforward multiplier equals the target
factor times `binRatio`. The two ratios on a pair multiply to `1` (`binRatio_pair`),
and the ratio at a fixed point is `1` (`binRatio_of_fixed`). Thus `prod_binRatio`
cancels all the extra factors on a set closed under `rootPairOn`.
