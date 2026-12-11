# The index density as a character times a determinant: proof

The module `Langlands.Representation.RealReductive.IndexDensityProof` proves
`Langlands.RealReductive.IndexDensityStatement` as the theorem
`Langlands.RealReductive.indexDensity_trace_mul_det`: for a linear real reductive group `R`
with maximal compact subgroup `K`, a Hermitian grading `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` of its
Harish-Chandra pair and a representation `σ_K` of `K` on a finite-dimensional complex space
`E`, the index density `φ_E = R.indexDensity Hg σK` satisfies

- (a) `φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹)|_{𝔭⁻})` on `K`
  (`indexDensity_eq_trace_mul_det`);
- (b) `φ_E` is continuous on `K` when the coefficients of `σ_K` are (`continuous_indexDensity`);
- (c) `φ_E(k x k⁻¹) = φ_E(x)` for `k, x ∈ K` (`indexDensity_conj`);
- (d) the left translates `x ↦ φ_E(k x)` of `φ_E|_K` span a finitely generated space
  (`indexDensity_translates_fg`).

## Proof

Write `τ_q(k) = Λ^q Ad(k)|_{𝔭⁻} ⊗ σ_K(k)` for the representation `HermitianGrading.indexRep`
of the module `IndexRepresentation`, so that `φ_E(k) = ∑_{q ≤ dim 𝔭⁻} (−1)^q tr τ_q(k⁻¹)` on `K`
(`indexDensity_coe`).

- (a) The trace of a tensor product of endomorphisms of finite free modules is the product of
  the traces (Mathlib's `LinearMap.trace_tensorProduct'`), so
  `φ_E(k) = tr σ_K(k⁻¹) · ∑_q (−1)^q tr Λ^q Ad(k⁻¹)|_{𝔭⁻}`, and the alternating sum is
  `det(1 − Ad(k⁻¹)|_{𝔭⁻})` by `Langlands.LinearAlgebra.exteriorPowerTraceDeterminant`.
- (b) The coefficients of `τ_q` are continuous on `K` (`continuous_indexRep_coefficient`), so
  are those of `k ↦ τ_q(k⁻¹)` since inversion is continuous, and a family of endomorphisms with
  continuous coefficients has continuous trace (`continuous_trace_of_coefficient`).
- (c) For any representation `ρ`, `tr ρ((k x k⁻¹)⁻¹) = tr(ρ(k) ρ(x⁻¹) ρ(k⁻¹)) = tr ρ(x⁻¹)`
  by `tr(AB) = tr(BA)` (`trace_representation_conj_inv`, stated for any group).
- (d) `span_translates_trace_fg`, stated for any group and any family of representations `τ_q`
  on finite free modules: choose a basis of each `W_q`; then
  `tr τ_q((k x)⁻¹) = tr([τ_q(x⁻¹)] [τ_q(k⁻¹)])` in matrices, so the translate by `k` of
  `x ↦ ∑_q c_q tr τ_q(x⁻¹)` is `∑_q c_q Ψ_q([τ_q(k⁻¹)])`, where
  `Ψ_q(M) = (x ↦ tr([τ_q(x⁻¹)] M))` is linear on the finite-dimensional space of matrices.
  The translates therefore lie in the finite sum of the ranges of the `Ψ_q`, which is finitely
  generated (`Submodule.fg_finset_sup`), and over `ℂ` a submodule of a finite-dimensional
  submodule is finitely generated. Applied with `W_q = ⋀^q 𝔭⁻ ⊗ E` and `c_q = (−1)^q`, this
  gives (d).

## Sources

The formula (a) is the identity `∑_i (−1)^i tr(Λ^i A) = det(1 − A)` applied to the definition
of the index density; for its role, see J.-P. Labesse, *Pseudo-coefficients très cuspidaux et
K-théorie*, Math. Ann. 291 (1991), 607–616, §2 (p. 609), as recorded in
`IndexDensityStatement.md`. The proofs of (b)–(d) are elementary and follow no printed source.
