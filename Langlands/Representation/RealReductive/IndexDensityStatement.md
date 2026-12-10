# The index density as a character times a determinant

Module `Langlands.Representation.RealReductive.IndexDensityStatement`, statement
`Langlands.RealReductive.IndexDensityStatement`. Nothing is proved here.

The index density `φ_E = R.indexDensity Hg σK` (module
`Langlands.Representation.RealReductive.IndexDensity`) is defined on `K` as an alternating
sum of traces on `Λ^i 𝔭⁻ ⊗ E`. The statement gives its closed form and the three properties
that `RegularizedMeasureOrbitalStatement` asks of a density on `K`.

## Statement

`IndexDensityStatement R` holds for every linear real reductive group `R` with
`K = R.maximalCompact`; no hypothesis on `G` is made. For every Hermitian grading
`Hg : HermitianGrading R.harishChandraPair` (`𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻`, module
`Langlands.Representation.Archimedean.HermitianGrading`), every finite-dimensional complex
vector space `E` and every representation `σK : Representation ℂ R.maximalCompact E`:

- (a) for every `k ∈ K`,
  `φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹) | 𝔭⁻)`. Here `Hg.minusAd k⁻¹` is the restriction
  of `Ad(k⁻¹)` to `𝔭⁻`, and the factor is the complex determinant
  `LinearMap.det (1 - Hg.minusAd k⁻¹)` of `1 − Hg.minusAd k⁻¹` on `𝔭⁻`;
- (b) if every matrix coefficient `k ↦ ℓ(σ_K(k) e)` (`e ∈ E`, `ℓ` a linear form on `E`) is
  continuous on `K`, then `k ↦ φ_E(k)` is continuous on `K`;
- (c) `φ_E(k x k⁻¹) = φ_E(x)` for all `k, x ∈ K`;
- (d) the functions `x ↦ φ_E(k x)` on `K`, for `k ∈ K`, span a finitely generated
  `ℂ`-submodule of the functions `K → ℂ`, that is, `φ_E` is `K`-finite on `K`.

The finiteness in (d) is written as in `RegularizedMeasureOrbitalStatement`. No continuity
of `σ_K` is assumed in (a), (c) and (d).

## Scope

The statement is linear algebra on `K`: the values of `φ_E` at points of `G` outside `K`
do not enter. It applies in particular to the groups `U(p, q)` with the grading
`H = diag(½ 1_p, −½ 1_q)`, and to a compact `G` with `H = 0` and `𝔭^± = 0`, where (a)
reads `φ_E(k) = tr σ_K(k⁻¹)`.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  607–616, §2, p. 609: the measure `ϕ_{P,γ}` on `K` is the Haar measure of `K` times the
  virtual character `χ_{P,γ} = tr(γ ⊗ ([S⁺] − [S⁻]))`, and its traces are taken against
  `conj χ_{P,γ}`: `π(conj ϕ) = ∫_K π(k) conj χ(k) dk`. `S⁺` and `S⁻` are genuine
  representations of the spin double cover `K̃` of `K`. On the inverse image `T̃` of a maximal
  torus `T ⊂ K`, at `t̃ = exp_{K̃} H`, Labesse prints
  `tr S⁺ − tr S⁻ = ∏_{α ∈ P_n} (e^{α(H)/2} − e^{−α(H)/2})` (p. 609, before Proposition 1).
  The comparison here uses the half-spin labels fixed by this printed product. For the
  chamber `P_n` of the roots of `T` in `𝔭⁺`, with `ρ_n` half their sum and `e^{ρ_n}` the
  genuine character of `K̃` whose square is the pullback of `det(Ad | 𝔭⁺)`, it gives
  `[S⁺] − [S⁻] = e^{ρ_n} ∑_i (−1)^i [Λ^i 𝔭⁻]` on `K̃`. With the genuine coefficient
  `γ = E ⊗ e^{−ρ_n}`, `γ ⊗ ([S⁺] − [S⁻])` descends to `K`, and for continuous `σ_K`,
  `conj χ_{P,γ} = φ_E` on `K`, with no sign. Labesse also displays `S⁺` and `S⁻` as the
  even and odd parts of an exterior algebra; read as the even and odd parts of `Λ 𝔭⁺` (twisted
  by `e^{−ρ_n}`), the labels swap in odd dimension and the index carries the factor
  `(−1)^{dim 𝔭⁻}`. The derivation, this comparison and the opposite chamber are in the
  Markdown of `Langlands.Representation.RealReductive.IndexDensity`.
  Source ID `labesse-1991-pseudo-coefficients-tres-cuspidaux`.
- The closed form (a) and the properties (b)–(d) are derived here from linear algebra
  (*Derivation*). They are stated in item S10.5‴ (X2) of the design note
  `notes/representation/real-reductive-groups-design.md`.

## Derivation

Write `A = Ad(k⁻¹)|_{𝔭⁻}` and `B = σ_K(k⁻¹)`. By definition,
`φ_E(k) = ∑_{i=0}^{d} (−1)^i tr(Λ^i A ⊗ B)` with `d = dim 𝔭⁻`.

- (a) The trace of a tensor product of endomorphisms of finite-dimensional spaces is the
  product of the traces, so `φ_E(k) = tr B · ∑_i (−1)^i tr Λ^i A`. Over `ℂ`, `A` is
  triangular in a suitable basis `v_1, …, v_d` with diagonal `z_1, …, z_d`; the wedge
  products `v_{j_1} ∧ ⋯ ∧ v_{j_i}`, `j_1 < ⋯ < j_i`, form a basis of `Λ^i 𝔭⁻` in which
  `Λ^i A` is triangular with diagonal `z_{j_1} ⋯ z_{j_i}`. So `tr Λ^i A` is the `i`-th
  elementary symmetric function of the `z_j`, and
  `∑_i (−1)^i tr Λ^i A = ∏_j (1 − z_j) = det(1 − A)`. For `i > d`, `Λ^i 𝔭⁻ = 0`, so the
  sum up to `d` is the whole alternating sum.
- (b) By (a), `φ_E(k)` is a polynomial in the matrix entries of `σ_K(k⁻¹)` and of
  `Ad(k⁻¹)|_{𝔭⁻}` in fixed bases. The first are continuous in `k` by the hypothesis, since
  inversion is continuous on `K`. The second are continuous because the adjoint action of
  `K` on `𝔤_ℂ` is continuous and `𝔭⁻` is `K`-stable (it is an eigenspace of `ad H` for the
  `K`-fixed element `H`).
- (c) `Ad(k x⁻¹ k⁻¹)|_{𝔭⁻}` and `σ_K(k x⁻¹ k⁻¹)` are the conjugates of `Ad(x⁻¹)|_{𝔭⁻}` and
  `σ_K(x⁻¹)` by `Ad(k)|_{𝔭⁻}` and `σ_K(k)`. Trace and determinant are invariant under
  conjugation, so (a) gives (c).
- (d) Put `τ = ⊕_i Λ^i 𝔭⁻ ⊗ E` with the grading sign `ε = ⊕_i (−1)^i`, a finite-dimensional
  representation of `K`. Then `φ_E(k x) = tr(ε τ(x⁻¹) τ(k⁻¹))`. In a basis of `τ` this is a
  linear combination, with coefficients depending on `k`, of the finitely many functions
  `x ↦ τ(x⁻¹)_{ab}`. So all the translates lie in a finite-dimensional space of functions
  on `K`, and a subspace of a finite-dimensional space is finitely generated.

## Use

The reduction `IndexFunctionReductionStatement` applies `RegularizedMeasureOrbitalStatement`
to `φ = φ_E`: (b), (c) and (d) are the hypotheses of that statement on its density, the
matrix coefficients of `σ_K` being continuous under `R.IsKTypeDifferential σK σ`.
Clause (iii) of `RegularizedMeasureOrbitalStatement` at an elliptic regular `k ∈ K` reads
`m · det_ℝ(1 − Ad(k) | 𝔭) · O_k(f) = φ_E(k)`. Substitute (a) for `φ_E(k)`. Factor the
real determinant through `𝔭_ℂ = 𝔭⁺ ⊕ 𝔭⁻` as
`det(1 − Ad(k) | 𝔭⁺) · det(1 − Ad(k) | 𝔭⁻)`. The eigenvalues of `Ad(k)` on `𝔭⁻` are the
conjugates of those on `𝔭⁺`, all of modulus one, so
`det(1 − Ad(k⁻¹) | 𝔭⁻) = det(1 − Ad(k) | 𝔭⁺)`. This factor is nonzero at an elliptic regular
`k`, and cancelling it gives clause (iii) of `IndexFunctionStatement`,
`m · det(1 − Ad(k) | 𝔭⁻) · O_k(f) = tr σ_K(k⁻¹)`. The proof of that reduction uses this
statement; it is not among the reduction's hypotheses.
