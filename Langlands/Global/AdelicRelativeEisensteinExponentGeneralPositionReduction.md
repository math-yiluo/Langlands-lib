# General position from the labels of each relative Eisenstein series

Module `Langlands.Global.AdelicRelativeEisensteinExponentGeneralPositionReduction`, namespace
`Langlands.Global`.

## Statement

The proposition `RelativeEisensteinExponentGeneralPositionReductionStatement` is the implication

`RelativeEisensteinGenericAffineLabelsStatement → RelativeEisensteinExponentGeneralPositionStatement`.

The premise (module `Langlands.Global.AdelicRelativeEisensteinGenericAffineLabelsStatement`)
concerns one relative Eisenstein series `E^Q_{Q_j}(ψ, ·)` of a square-integrable form: in every
real chart there are finite affine lists of exponent labels that give polynomial-orbit expansions
of its constant terms along all standard `R ⊆ Q` on an open dense set of imaginary parameters,
with nonpositive normalized offsets on the relative fundamental coweights, and slope variation
along an imaginary parameter of zero central component in the case of equality. The conclusion
(module `Langlands.Global.AdelicRelativeEisensteinExponentGeneralPositionStatement`) concerns two
such series, at least one from a proper `Q_j ⊊ Q`: off a set whose trace on the pairs with equal
central components is closed with empty interior there, the constant terms of both series along
every `R ⊆ Q` have finite polynomial-orbit expansions whose paired exponents
`λ + λ̄' − 2ρ_R` are nonzero on every relative fundamental coweight of `𝔞_R^Q`. The full
hypotheses and conclusions of the two propositions are described in their Markdown pages.

The theorem `relativeEisensteinExponentGeneralPosition_of_genericAffineLabels` proves the
implication, and `relativeEisensteinExponentGeneralPositionReduction` restates it as a proof of
`RelativeEisensteinExponentGeneralPositionReductionStatement`.
The proof carries out the nondegeneracy argument in the proof of Proposition 5 of E. Lapid,
*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13
(2011), §6, printed p. 323 (`lapid-2011-asymptotic-inner-product-truncated-eisenstein`).

## Proof

1. *Positive matrix size.* The single-series proposition assumes `0 < N` for the closed
   immersion `rho : G → GL_N`. One of the source parabolics `Q_j` is proper in `Q`, so the
   nested index is strictly smaller. The published theorem
   `StandardParabolicFamily.positive_matrixRank_of_proper_nestedParabolic` (module
   `Langlands.Global.AdelicProperNestedParabolicMatrixRank`) then gives `0 < N`. Apply the
   single-series proposition to both inducing forms, in the charts `e₁` and `e₂`. This gives
   affine lists `a₁ R`, `a₂ R` for every standard `R`.
2. *A witness for each test.* Fix `R ≤ Q`, labels `A λ + c` from `a₁ R` and `A' λ' + c'` from
   `a₂ R`, a simple root `α` of `Q` outside `R`, and the coweight `H`. The private lemma
   `exists_nonzero_of_coweight_signs` gives a real parameter `x` of the first source, with zero
   central component, at which the paired exponent with the second parameter at `0` is
   nonzero. If the paired exponent is nonzero at the origin, take `x = 0`. Otherwise its real
   part vanishes. Conjugation does not change the real part of the pairing with `H` (private
   lemma `re_pairingAt_conj`). So this real part is
   \(\operatorname{Re}\langle c-\rho_R,H\rangle+\operatorname{Re}\langle c'-\rho_R,H\rangle\),
   a sum of two numbers that are nonpositive by the sign conditions of both lists. Both
   therefore vanish. The equality case of the first sign condition gives `t` with zero central
   component and \(\langle A(it),H\rangle\ne0\). Adding this slope term to the zero value at
   the origin gives a nonzero value at `x = t`. The pair `(e₁⁻¹ x, 0)` lies in the subspace `Y`
   of equal central components and witnesses the test.
3. *Exceptional set of the labels.* With these witnesses,
   `exists_pairedRelativeExponentExceptionalSet_of_affine` (module
   `Langlands.Global.AdelicRelativeEisensteinAffineExponentAvoidance`) applied to `Y` gives `Z`
   with `Y ∩ Z` closed, `Y ∖ Z` dense in `Y`, and all paired exponents nonzero off `Z`.
4. *Common expansion domains.* For each series, the private lemma
   `exists_common_trace_of_genericAffineLabels` intersects the finitely many open dense sets of
   the expansions along the standard `R ≤ Q`. At each parameter it takes the maximum of the
   finitely many degree bounds, using `hasPolynomialOrbit_of_degree_le`. This gives open dense
   `U ⊆ ℝ^{n₁}` and `U' ⊆ ℝ^{n₂}`.
5. *Density on the subspace.* The published theorem `dense_restrict_equalAmbientParameterProduct`
   (module `Langlands.Global.AdelicEqualAmbientParameterProjections`) shows that `U × U'` meets
   `Y` in a dense subset of `Y`. An open dense set and a dense set intersect densely, so `Y ∖ Z`
   meets `U × U'` densely.
6. *Conclusion.* The exceptional set is `Z ∪ (U × U')ᶜ`. Its trace on `Y` is closed and its
   complement in `Y` is dense. At each remaining pair, the two expansions of step 4 with the
   larger of their degree bounds give the decompositions, and step 3 gives the nonvanishing.

Provenance: derived. Lapid's proof uses Lemma 6 to rule out identically satisfied pole equations
and then takes parameters off the resulting hyperplanes. The theorem works on the subspace of
equal central components, uses the open dense expansion domains of the continued series, and
gets the witness in the equality case from the slope variation in the single-series proposition.
