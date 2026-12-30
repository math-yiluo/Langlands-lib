# Reduction of the middle-degree Galois representation of Clozel's transfer

> **Conditional reduction.** The earlier CM chart in this reduction requires a separate justification. Keep all premises explicit. For a trace at `vθ` on the normalized tower the right-frame test has index `θ.comp (starRingEnd ℂ)`. When matching a prescribed output place, also transport the Galois representation by CM conjugation. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

The module `Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisReductionStatement`
states one `Prop`-valued definition, `HarrisMiddleDegreeGaloisReductionStatement`
(namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`). It says that the
middle-degree Galois statement `HarrisMiddleDegreeGaloisStatement` of the module
`Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisStatement` follows from
Kottwitz's theorem without purity, the comparisons between a level and the tower, the
good primes, and the arithmetic normalization of the module
`Langlands.Galois.HarrisMiddleDegreeNormalizationStatement`. The module does not prove it.

## Setting

As in `HarrisMiddleDegreeGaloisStatement`: `E` is a totally real field, `F` a CM quadratic
extension of `E`, `A` a finite-dimensional `F`-algebra,
`D : CentralSimpleUnitaryData E F A (r + 1)` a central simple algebra of degree
`n = r + 1` with an involution of the second kind (similitude group `G`), `L` an imaginary
quadratic field with `τ₀ : L → ℂ`, and `C` Harris's signature charts for `D` with respect
to `harrisCMSection E (algebraMap L F) τ₀`. The definition also takes the Library's
prerequisites of the PEL moduli problem (`preservation`, …, `htor`), the representability
`q : CMRepresentabilityStatement …`, the dual abelian scheme statements `existence` and
`geometry`, and the coarse rigidity `hRigid` at every small level, which define the tower
`cmGeometricSchemeTower` and its `λ`-adic cohomology.

Universe parameters, in this order: `wS`, `wR` (the universes of the derived categories
of the level sheaves and of the coefficient modules) and `uV` (the universe of the
carrier of the Galois representation in the conclusion).

## The statement

`HarrisMiddleDegreeGaloisReductionStatement.{wS, wR, uV} D C … hRigid` is the implication

1. `RightFrame.CMHarrisKottwitzTraceIdentityStatement.{wS, wR}` for every number field
   `K`, every algebraic representation `ρ` of `G` over `K` on a finite-dimensional space
   `W` and every small level `U`;
2. `CMHarrisKottwitzRegularVanishingStatement.{wS, wR}` for every `K`, `ρ`, `U`;
3. `CMHarrisLambdaLevelComparisonsStatement.{wS, wR}` for every `K`, `ρ`, `U`;
4. `HarrisMiddleDegreeGoodPrimesStatement D`;
5. `Langlands.GaloisRepresentation.HarrisMiddleDegreeNormalizationStatement.{uV, 0, 0}`
   (output carrier in `uV`; spectra and the input multiplicity space in the universe `0`)

together imply `HarrisMiddleDegreeGaloisStatement.{wS, wR, uV}` for the same data.

The universe `0` in item 5 matches the data of `HarrisMiddleDegreeGaloisStatement`: the
spectrum of the matching clause of `RightFrame.IsClozelSimilitudeTransfer` is attached
through `HasSpectralSystem.{0, 0}`, and the middle-degree multiplicity space
`cmHarrisLambdaHeckeMultiplicityObjects`, for `π_f` and `K_λ` in `Type`, is an object of
`Objects.{0, 0, 0}`.

## Intended derivation

Fix the data of `HarrisMiddleDegreeGaloisStatement`: a division algebra, `3 ≤ n` or a
second real place, a cuspidal class `c` of `GL_n` over `F`, a transfer output
`(K, j, π_f, ρ, U)` with `IsClozelSimilitudeTransfer D C c j π_f ρ U`, the
derived-category instances, the occurrence `CMHarrisMiddleDegreeOccurs`, a prime `ℓ` and
`ιℓ : ℂ ≅ ℚ̄_ℓ`.

1. *Coefficient place.* `exists_compatibleCoefficientCompletionEmbedding` (module
   `Langlands.Galois.CoefficientIdentification`), applied to `ιℓ⁻¹` and `j`, gives a
   finite place `λ` of `K` of residue characteristic `ℓ` and a continuous
   `f : K_λ → ℚ̄_ℓ` with `f(x) = ιℓ(j(x))` for `x ∈ K`. The place `λ` lies above the place
   `rationalPrimePlace ℓ` of `ℚ`.
2. *Kottwitz's theorem in the middle degree.* The transfer gives the admissibility and
   absolute irreducibility of `π_f` and the irreducibility and regular highest weight of
   `ρ`. With items 1 and 2, the Library theorem
   `RightFrame.cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity` gives
   `RightFrame.CMHarrisKottwitzRegularMiddleDegreeStatement`: an integer `a` such that,
   under the fixed-vector comparisons in all degrees, `a ≠ 0` exactly when the Hecke
   multiplicity space in degree `n − 1` is nonzero, and a finite set `S` of primes with
   the chart clause below.
3. *Positivity.* Item 3 (with the division hypothesis and admissibility) gives the
   fixed-vector comparison in every degree, the continuity of the Galois action on the
   level cohomology in degree `n − 1` and the finiteness of the middle-degree
   multiplicity space. The occurrence hypothesis makes that space nonzero, so `a ≠ 0`;
   put `a' = |a| > 0`, and let `W_λ = cmHarrisLambdaHeckeMultiplicityObjects` in degree
   `n − 1`, a continuous representation of `Gal(F̄/F)` over `K_λ`.
4. *Good primes.* Item 4 for `U` and `π_f` gives a finite set `S₂`. The transfer gives a
   finite set `S₁`, an algebraic Hecke character `μ` of `F` and a spectrum `s` of `c`.
   Let `p₀` be a prime outside `S ∪ S₁ ∪ S₂ ∪ {ℓ}`. Item 4 supplies that `F` is unramified
   at `p₀`, a standard unramified chart whose level is the `p₀`-component of `U`, and a
   factorization `π_f ≅ π_{p₀} ⊗ π^{p₀}`. For every `θ : ℂ → ℚ̄_{p₀}` with `v_θ` outside
   the exceptional set of `s`, the transfer gives a right-frame Kottwitz polynomial
   `P ∈ K[X]` of `π_{p₀}` and, for every uniformizer `ϖ` at `v_θ`, the roots of `j(P)`:
   `q_{v_θ}^{(n−1)/2} μ_{v_θ}(ϖ) tᵢ`, with `tᵢ` the eigenvalues of `s` at `v_θ`. The chart
   clause of step 2 gives that `W_λ` is unramified at `v_θ` with Euler polynomial the
   reverse of `(P^{a'})` mapped to `K_λ`.
5. *Every place above `p₀`.* A finite place `w` of `F` above `p₀` is `v_θ` for some `θ`: an
   embedding `F → ℚ̄_{p₀}` inducing `w`, together with the complex embedding
   `Φ(τ_distinguished)`, extends to a ring isomorphism `ℚ̄_{p₀} ≅ ℂ`
   (`exists_padicAlgClComplexEquiv_extending`). Only finitely many finite places of `F` lie
   above the finitely many primes in `S ∪ S₁ ∪ S₂ ∪ {ℓ}`. So the hypothesis of the
   normalization holds at all but finitely many finite places `w ∉ s.exceptional`.
6. *Normalization.* Item 5, applied to `F`, `c`, `s`, `K`, `j`, `μ`, `ℓ`, `ιℓ`, `λ`, `f`,
   `a'` and `W_λ`, gives `R : Objects.{0, 0, uV} F ℚ̄_ℓ` of dimension `a' n` with
   `IsClozelAssociatedAt.{0, 0, uV, 0} c ιℓ R a'`; with `0 < a'` this is the conclusion.

This is the end of Clozel's proof of Théorème 5.3 (printed pp. 141–142) and of its CM
analogue Théorème 5.7 (§5.3, printed pp. 142–144): Kottwitz's theorem gives the Euler
factors of the middle-degree multiplicity space as powers of the Kottwitz polynomial,
Clozel's unramified matching identifies that polynomial with the Satake parameters of
the cuspidal representation up to the character `μ`, and the twist by the inverse of
`μ` gives the arithmetic normalization.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145: the end of the proof of
  Théorème 5.3, printed pp. 141–142, and §5.3 (Théorème 5.7), printed pp. 142–144.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665: Theorem 1, printed p. 657, and the
  regular case, printed p. 658 (only the middle degree survives).
