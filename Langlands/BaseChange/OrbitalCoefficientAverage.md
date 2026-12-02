# Orbital integrals of matrix coefficients from local bounds and continuity

Lean module: `Langlands.BaseChange.OrbitalCoefficientAverage`, namespace
`Langlands.BaseChange`. The module proves the representation-theoretic half of Clozel's
proof of Proposition 5 (ii): Lemma 2 (the averaging identity from Schur orthogonality), the
interchange of integrations, and the limit that recovers the orbital integral at `γ` from
averages over small neighbourhoods. The analytic input, absolute convergence and local
behaviour of the elliptic orbital integrals of the coefficient, enters as hypotheses, and in
the last theorem as the proposition `EllipticOrbitalCoefficientContinuityStatement`.

## Source

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in Barker and Sally (eds.), *Harmonic Analysis on Reductive Groups*, Progr. Math. 101,
Birkhäuser (1991), §3: Proposition 5 (ii) on printed p. 108 (PDF p. 119), Lemma 2 and the
proof of (ii) on printed pp. 109–110 (PDF pp. 120–121). Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`.

Clozel applies Lemma 2 to `S = π(φ)` for a test function `φ`, obtaining
`trace π(φ) = d(π) ∫_{Z\G} ∫_G f(x h x⁻¹) φ(h) dh dx` for the coefficient `f` with `f(1) = 1`.
For `φ` the characteristic function of a compact neighbourhood `ω` of `γ` in the regular
elliptic set, he interchanges the integrations using that the inner orbital integrals
converge absolutely and are locally constant in `h ∈ ω`, and lets `φ` tend to the Dirac
distribution at `γ`. The module follows this route with two changes. Local constancy is
replaced by two weaker properties: a uniform bound on the absolute orbital integrals near
`γ`, and continuity of the signed orbital integral at `γ`. The limit is taken by an
`ε`-argument with characteristic functions of compact open neighbourhoods of `γ` on which the
character is the constant `c`.

## Conventions

`G` is a topological group, `Z = Subgroup.center G`, and `q.out` is the chosen representative
of a coset `q ∈ G ⧸ Z`. A coefficient is `y ↦ ℓ(π(y) v)` for a vector `v` and a smooth
functional `ℓ : SmoothDual π`. The formal degree is a real number `d` with
`IsCentralFormalDegree μ π d` (module `Langlands.BaseChange.CentralQuotientFormalDegree`): `d > 0`
and the Schur orthogonality relations on `G ⧸ Z` with constant `d⁻¹`. The distribution
character `Character.distribution μG π hπ` uses a Haar measure `μG` on `G`, and
`HasLocalValue μG Θ γ c` says that `Θ(f) = c ∫ f dμG` for test functions `f` supported in some
open neighbourhood of `γ` (module `Langlands.JacquetLanglands.LocalCharacter`).

## Declarations

The two lemmas in `Langlands.BaseChange.CentralQuotientConjugation` give independence from the
coset representative and joint continuity of the conjugation map on `(G ⧸ Z) × G`.

- `integrable_centralConjugationKernel_of_bound`: for continuous integrable `f` and continuous
  `c` on a second-countable `G`, if `∫⁻_{G/Z} |c(q.out x q.out⁻¹)| dμ(q) ≤ B < ∞` at every `x`
  with `f(x) ≠ 0`, the kernel `(q, x) ↦ f(x) c(q.out x q.out⁻¹)` is integrable for `μ × μG`.
  Measurability comes from continuity; the lower integral of the norm is computed by Tonelli
  (`lintegral_prod_symm'`) and bounded by `B ∫ |f| dμG`.
- `exists_integrable_conjugatedTraceCoefficient` (Clozel's Lemma 2 with `S = π(f)`): for an
  admissible `π` with formal degree `d` and a Schwartz–Bruhat function `f`, there is an
  integrable `P` on `G ⧸ Z` with `P(gZ) = ∫_G f(x) ℓ(π(g x g⁻¹) v) dμG(x)` and
  `∫ P dμ = d⁻¹ ℓ(v) Θ_π(f)`. Proof: `f` is bi-invariant under a compact open subgroup `K`
  (`Hecke.TestFunction.commonCompactOpenBiInvariance`), so the integrated operator `π(f)` maps
  into the finite-dimensional space of `K`-fixed vectors. With a basis `bᵢ` of that space and
  the smooth functionals `Lᵢ = (coordinate i) ∘ π(f)` (made smooth through the `K`-average),
  `π(f) y = ∑ᵢ Lᵢ(y) bᵢ` and `Θ_π(f) = ∑ᵢ Lᵢ(bᵢ)`
  (`Character.distribution_eq_fixedVectors`, trace in the basis). By
  `Hecke.integratedAction_dual`, `ℓ(π(g) π(f) π(g)⁻¹ v) = ∫ f(x) ℓ(π(g x g⁻¹) v) dx`, which is
  `∑ᵢ ℓ(π(g) bᵢ) Lᵢ(π(g⁻¹) v)`. Each term is integrable with integral `d⁻¹ ℓ(v) Lᵢ(bᵢ)` by the
  Schur relations of `IsCentralFormalDegree`, and the sum is `d⁻¹ ℓ(v) Θ_π(f)`.
- `distribution_eq_integral_conjugatedCoefficient`: if the kernel
  `(q, x) ↦ f(x) ℓ(π(q.out x q.out⁻¹) v)` is integrable for `μ × μG`, then
  `ℓ(v) Θ_π(f) = d ∫_G f(x) (∫_{G/Z} ℓ(π(q.out x q.out⁻¹) v) dμ(q)) dμG(x)`. This is the
  previous identity after exchanging the integrals (`integral_integral_swap`) and multiplying
  by `d ≠ 0`.
- `integral_orbitalCoefficient_eq_of_tendsto`: let `o x` be a function on `G ⧸ Z` with
  `o x (gZ) = ℓ(π(g x g⁻¹) v)` and `O(x) = ∫ o x dμ`. Assume the character has the local value
  `c` at `γ`, every `o x` with `x` in an open neighbourhood `U` of `γ` is integrable with
  `∫ |o x| dμ ≤ B`, and `O` is continuous at `γ`. Then `O(γ) = d⁻¹ ℓ(v) c`. Proof: given
  `ε > 0`, choose by `exists_isCompact_isClopen_subset` a compact open `K ∋ γ` inside `U`,
  inside the neighbourhood where the character is `c`, and inside `{x : |O(x) − O(γ)| < ε}`.
  For the characteristic function `f = 1_K` the kernel is integrable by
  `integrable_centralConjugationKernel_of_bound` (with the bound `B` on `K`), so the previous
  theorem gives `ℓ(v) c m = d ∫_K O`, where `m = μG(K) > 0` and `Θ_π(1_K) = c m`. Hence
  `∫_K (O − O(γ)) = (d⁻¹ ℓ(v) c − O(γ)) m`, while the left side has absolute value at most
  `ε m`. Dividing by `m` gives `|O(γ) − d⁻¹ ℓ(v) c| ≤ ε` for every `ε > 0`.
- `integral_orbitalCoefficient_eq_of_tendsto_generalLinear`: the previous theorem for
  `G = GL_n(F)` over a nonarchimedean local field, with the Borel σ-algebra on
  `GL_n(F) ⧸ Z` (`centralQuotientMeasurableSpace`) and any Haar measure `μ` there. The value at
  `γ` is given in the form `HasCharacterValue π hπ γ c`, which provides the local value for
  every Haar measure on `GL_n(F)`; the proof uses `Measure.haar` for the Borel σ-algebra,
  which is right invariant by `generalLinear_haar_rightInvariant`. Only admissibility of `π`
  is used.
- `ellipticOrbitalCoefficient_of_continuity`: `EllipticOrbitalCoefficientContinuityStatement`
  implies `EllipticOrbitalCoefficientStatement`. Given `F`, `n > 0`, `μ`, an irreducible
  square-integrable `π`, `d`, a regular elliptic `γ` with character value `c`, `v` and `ℓ`, the
  continuity statement supplies `o`, `U` and `B`; the function `o γ` is integrable since
  `γ ∈ U`, and its integral is `d⁻¹ ℓ(v) c` by the previous theorem applied to the admissible
  representation `π`.
