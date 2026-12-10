# Proof of `UnitaryGlobalizationStatement`

Module: `Langlands.Representation.RealReductive.UnitaryGlobalizationProof`.

`Langlands.RealReductive.unitaryGlobalization : UnitaryGlobalizationStatement.{u, v, w}` proves
Harish-Chandra's unitary globalization theorem for linear real reductive groups, as stated in
`Langlands.Representation.RealReductive.UnitaryGlobalizationStatement`. Let `(ρ, π)` be an
admissible `(𝔤_ℂ, K)`-module with a positive definite `K`-invariant Hermitian form `b` that is
skew under `𝔤`. Then

- (existence) there is a unitary globalization `(H, e)`:
  `UnitaryCompletion.exists_isUnitaryGlobalization`
  (`Langlands.Representation.RealReductive.GlobalizationExistence`);
- (uniqueness) any two unitary globalizations are related by a unitary `G`-isomorphism
  compatible with the embeddings: `exists_unitary_intertwiner`
  (`Langlands.Representation.RealReductive.GlobalizationUniqueness`).

The finite generation hypothesis of the statement is not used. The group `G` need not be
connected.

## Route

The proof differs from N. R. Wallach, *Real Reductive Groups I*, Lemma 6.A.4.1 (printed
pp. 220–221), Theorem 6.A.4.2 (pp. 221–224) and Theorem 3.4.11 (pp. 85–86), as follows.

1. The factorial estimate for words `π(1 ⊗ Y_{a₀}) ⋯ π(1 ⊗ Y_{a_{n-1}})` in a basis of `𝔤`
   extends Wallach's Lemma 6.A.4.1. There the Casimir operator of `𝔤` acts by a scalar and
   powers `Xⁿ` of a single `X ∈ 𝔤` are estimated. Here the Casimir operator of `𝔤` is only
   locally finite, which follows from admissibility. The proof is a spectral argument on the
   pre-Hilbert space `(V, b)`. The Casimir operator of `K` controls the growth of spectral
   support under each `π(1 ⊗ Y_a)`. The Casimir operator of `𝔤` commutes with every
   `π(1 ⊗ Y_a)` and so gives a lower spectral bound on the word orbit of each vector
   (`Langlands.Analysis.SkewFamilyGrowth`,
   `Langlands.Representation.RealReductive.InfinitesimalFactorialBound`).
2. Let `ι : V → H` be the map into the completion `H` of `(V, b)`. For small `Z` and `v ∈ V`
   the series `∑ (n!)⁻¹ ι(π(1 ⊗ Z)ⁿ v)` converges in `H`. It preserves the norm of `b`, and
   extension from the dense subspace `ι(V)` gives isometries `U Z` of `H`
   (`Langlands.Analysis.OperatorExponential`, `Langlands.Analysis.SkewExponential`,
   `Langlands.Representation.RealReductive.UnitaryCompletion`).
3. The local group law `U X U Y = U Z` for `exp Z = exp X exp Y` near `0` comes from the
   derivative of the exponential series along a curve (the `dexp` formula,
   `Langlands.Analysis.ExponentialCurve`, `Langlands.Representation.RealReductive.LocalGroupLaw`).
4. The isometries extend to all `X ∈ 𝔤` by powers, with a near-diagonal law
   (`Langlands.Representation.RealReductive.GlobalExponential`). For `W ∈ 𝔨₀` of small norm,
   `U W` agrees with the extension of `ρ(exp W)` to `H`
   (`Langlands.Representation.RealReductive.KCompatibility`). Agreement for all `W ∈ 𝔨₀`
   follows later from the group representation of step 5: `globalRep (exp W) = Ug W`
   (`globalRep_exp`), `globalRep k = ρ̄(k)` for `k ∈ K` (`globalRep_compact`), and
   `exp W ∈ K` (`exp_mem_maximalCompact`).
5. With the Cartan decomposition `G = exp(𝔭) K`, the operators `globalRep (exp Y k) = Ug Y ∘ ρ̄(k)`
   form a strongly continuous unitary representation. Multiplicativity is proved by uniqueness
   for a linear differential equation
   (`Langlands.Representation.RealReductive.GlobalizationGroupLaw`), in place of integrating the
   Lie algebra representation on a connected group.
6. The image of `V` is exactly the space of smooth `K`-finite vectors
   (`Langlands.Representation.RealReductive.GlobalizationExistence`, using
   `Langlands.Analysis.CompactAverageRange`).
7. Uniqueness uses the density of smooth `K`-finite vectors in any Fréchet representation
   (`Langlands.Representation.RealReductive.HarishChandraSpaceDense`), the same differential
   equation, and the Cartan decomposition, in place of the analyticity of matrix coefficients.
