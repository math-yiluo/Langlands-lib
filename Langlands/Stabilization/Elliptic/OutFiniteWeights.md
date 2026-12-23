# Weights of a commutative family of skew-Hermitian matrices

The module `Langlands.Stabilization.Elliptic.OutFiniteWeights` is the counting step of the
finiteness of outer automorphism groups of endoscopic data
(`Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof`). Write `conjLin w X = w X w⁻¹`
(`Langlands.Endoscopy.Data.OutKernel.conjLin`).

**Theorem** (`exists_weight_map`). Let `𝔱` be a real subspace of `n × n` complex matrices
whose elements are skew-Hermitian (`Tᴴ = -T`) and pairwise commute. There is a map
`Φ : GL_n(ℂ) → (Fin n → Fin n)` such that, for `w, w'` whose conjugations map `𝔱` into
itself, `Φ w = Φ w'` implies `w T w⁻¹ = w' T w'⁻¹` for every `T ∈ 𝔱`.

So the restrictions to `𝔱` of such conjugations take at most `n ^ n` values. In the classical
picture, `w` permutes the weights of `𝔱` on `ℂⁿ`, and the permutation determines its action
on `𝔱`.

## Proof

1. *Simultaneous diagonalization* (`exists_unitary_diagonal`). The trace form is positive
   definite on matrices and `ad T` is skew for it when `T` is skew-Hermitian. So
   `exists_regular_of_commute` (in `Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus`)
   gives `H₁ ∈ 𝔱` whose commutant meets `𝔱` in the commutant of all of `𝔱`. The matrix `i H₁`
   is Hermitian. Its unitary eigenvector matrix `U` (spectral theorem,
   `Matrix.IsHermitian.eigenvectorUnitary`) diagonalizes `i H₁`, hence every element of `𝔱`.
2. *Targets.* Let `S = U⁻¹ 𝔱 U`, a set of diagonal matrices (`IsDiagonalSet`), and let `w`
   map `S` into itself by conjugation. Say `j` is a *target* of `i` (`IsTarget S w i j`) when
   `(w X w⁻¹)_{jj} = X_{ii}` for all `X ∈ S`. Every `i` has a target: compare the entries of
   `(w X w⁻¹) w = w X` in a row `j` where column `i` of `w` is nonzero (`exists_isTarget`).
   If `w` maps `S` onto `S`, every `j` is the target of some `i`, by the same argument for
   `w⁻¹` (`exists_isTarget_of`). Let `target S w i` be a chosen target.
3. *Targets determine the action* (`conjLin_eq_of_target_eq`). If `w` maps `S` onto `S`, `w'`
   maps `S` into `S`, and both have the same chosen targets, then they agree on `S`. Both
   images are diagonal, and each diagonal entry `j` is `X_{ii}` for an `i` with target `j`.
4. A conjugation is injective (`conjLin_injective`). So a conjugation mapping the
   finite-dimensional real space `𝔱` into itself maps it onto itself
   (`conjLin_surjective_of_mapsTo`), and step 3 applies to `U⁻¹ w U` and `U⁻¹ w' U`. Put
   `Φ w = target S (U⁻¹ w U)`.
