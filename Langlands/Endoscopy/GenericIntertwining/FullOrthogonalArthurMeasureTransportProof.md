# Arthur's measures for `O_{2m+2}` under conjugation by Tits lifts

The module `Langlands.Endoscopy.GenericIntertwining.FullOrthogonalArthurMeasureTransportProof`
proves `FullOrthogonalArthurMeasureTransportStatement`, stated in the module
`FullOrthogonalArthurMeasureStatement`, as the theorem
`Langlands.Endoscopy.GenericIntertwining.fullOrthogonalArthurMeasureTransport`.

## Statement

Let `G = ClassicalTits.Even.fullPoints m d` be the full orthogonal group `O_{2m+2}` over a
p-adic field `F`, with standard parabolics `fullParabolic hf F s`. Let `K` be a field of
characteristic zero over `F` containing a square root `r` of `d`. Let
`x : Lift (fullParabolic hf F s) (fullParabolic hf F t)` be a Weyl lift whose representative
`x̃` reads in `fullFrame m d r hr` as the Tits matrix `ClassicalTits.matrix .even K a` of a
signed permutation `a`. Take `Q, Q'` in the set `P(M)` of parabolic decompositions with Levi
factor `M = (fullParabolic hf F s).M` conjugate to standard ones, and suppose `x` carries them
to `R, R'`. Then for `Φ (y) = Φ' (x̃ y x̃⁻¹)` the integrals of `Φ` against
`fullOrthogonalArthurMeasure F m d μF Q Q'` and of `Φ'` against
`fullOrthogonalArthurMeasure F m d μF R R'` agree.

## Proof

In `Langlands.Endoscopy.GenericIntertwining`, the measure
`fullOrthogonalArthurMeasure F m d μF` is `arthurMeasure μF.val.measure X c` for
the root vectors `X = EvenOrthogonalArthurMeasure.rootVectors m F d` and the factors
`c = EvenOrthogonalArthurMeasure.factors m F d`. The proof applies
`arthurMeasure_lintegral_conj_of_prod` (module `ArthurMeasureScaledConjugation`),
which needs four inputs:

1. **Root vectors.** `exists_rootVectors_conj_full` (module `EvenOrthogonalRootConjugation`),
   applied to `x̃`, gives a bijection `σ` of `roots m` and units `ε_q` with
   `x̃ X_q x̃⁻¹ = ε_q X_{σ q}`.
2. **Scaling of the Haar measure.** Multiplication by `ε_q` pushes `μF` forward to
   `|ε_q|⁻¹ • μF` by `Langlands.HarmonicAnalysis.padicScalarHaarScaling`, where `|·|`
   is the normalized absolute value. Thus the product condition uses `k_q = |ε_q|⁻¹`.
3. **The product condition** `∏ c_q k_q = ∏ c_{σ q}` over `S = movingRoots F X N_Q N_{Q'}`.
   `exists_rootVectors_conj_full` gives it for every `S` that is closed under `rootPairOn`
   when `d` is not a square. In that case `X q = rootVector m d q` by the definition of
   `rootVectors`, and `S` is closed under `rootPairOn` by `movingRoots_rootPair` (module
   `EvenOrthogonalMovingRoots`). The rotation `u ∈ M` with `β ≠ 0` that this needs comes
   from `exists_rot_mem_fullM`.
4. **Measurability.** The coset map `t ↦ cosetOf (expMat (∑ t_q X_q))` is measurable for the
   Borel σ-algebras (`measurable_cosetOf_expMat`, module
   `SplitBCArthurMeasureTransportProof`). It uses that `N_{Q'}` is closed and that `F`,
   `GL_{2m+2}(F)` and `G` are second countable (`LocalFieldTopology.secondCountableTopology`,
   `LocalFieldTopology.generalLinear_secondCountableTopology`).
