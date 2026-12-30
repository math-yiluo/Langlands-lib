# Archimedean expansion of the same-Levi intertwining integrals of split `Sp_{2n}` and `SO_{2n+1}`

Module `Langlands.Global.SplitBCArchimedeanExpansionStatement`, namespace
`Langlands.Global.ClassicalMatrixModel`.

## Mathematical content

Let `K` be a number field, `G = splitBC K b n` the split group `Sp_{2n}` (`b = .sp`) or
`SO_{2n+1}` (`b = .oddSO`) over `K`, `c` cuts of `n` with widths `n_k` and standard Levi
subgroup `M = standardLevi K b n c ≅ GL_{n_1} × ⋯ × GL_{n_r} × G_-`,
`G_- = splitBC K b (n - c.last)`, and `P`, `P'` the block parabolics
`chamberParabolic K b n e`, `chamberParabolic K b n e'` of two chamber weights of `c` (module
`Langlands.Global.SplitBCSameLeviIntertwining`), with unipotent radicals `N_P`, `N_{P'}`.

In the proof of Proposition 2.3.1 of J. Arthur, *The endoscopic classification of
representations: orthogonal and symplectic groups* (AMS Colloquium Publications 61, 2013,
§2.3, p. 85), the global operator is written as `M_{P'|P}(π̇_λ) = r_{P'|P}(π̇_λ) R_{P'|P}(π̇_λ)`
with `R_{P'|P}(π̇_λ) = ⊗_v R_{P'|P}(π̇_{v,λ})` ((2.3.13)–(2.3.14)), and Arthur uses at the
archimedean places the product formula (2.3.15), "the concrete form of [A7, Theorem 2.1(R2)]".
Behind the factor at the archimedean places is the archimedean intertwining integral and its
meromorphic continuation in `λ`. This module defines that integral on functions on `G(𝔸_K)` and
states, without proof, that on a form `φ ∈ 𝒜_P` induced from an irreducible cuspidal
representation of the blocks and an irreducible discrete summand of `G_-` it acts by finitely
many coefficients meromorphic in `λ`, and that the archimedean operator back from `P'` to `P`
acts in the same way, by absolutely convergent integrals, on the resulting functions.

## Definitions

- `archimedeanIntertwining he he' hK hK' mu φ λ x`, for chamber weights `e`, `e'` (`he`, `he'`),
  a subgroup `𝒦 ≤ G(𝔸_K)` with `P(𝔸)𝒦 = P'(𝔸)𝒦 = G(𝔸)` (`hK`, `hK'`), a Borel measure `mu` on
  `AwayQuotient K b n e e' (archimedeanSubgroup K b n)`, the quotient
  `(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)` of the archimedean points (module
  `Langlands.Global.SplitBCPlaceIntertwining`), `φ : G(𝔸_K) → ℂ` and `λ ∈ X^*(P) ⊗ ℂ`
  (`ComplexCharacterParameter K (chamberParabolic K b n e)`):

  `m_{P'}(x)^{-λ'} ∫_{(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)} φ_λ(n x) dn`,

  that is `hK'.heightPower (-λ') x` times `weylQuotientIntegral` along the inclusion of the
  archimedean points of the twist `φ_λ = hK.parameterTwist φ λ`, where
  `λ' = weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') λ` is the transport
  of `λ` to `X^*(P') ⊗ ℂ` through `M`. It is the archimedean factor of
  `sameLeviIntertwiningOperator` (integral form of the factorization in
  `SplitBCPlaceFactorizationStatement`), with the global heights of `x`.
- `finiteHeightFactor he he' hK hK' λ x = m_P(x_f)^λ · m_{P'}(x_f)^{-λ'}`, where
  `x_f = ofFinite (finite x)` is the finite component of `x` placed in `G(𝔸_K)` with trivial
  archimedean components (module `Langlands.Global.AdelicGroupProduct`), and `m_P(·)^λ` is
  `hK.heightPower λ`.
- `IsArchimedeanIntegrable hK mu φ λ x`: the integrand `q ↦ φ_λ(n_q x)` of
  `archimedeanIntertwining … mu φ λ x` (with `n_q = Quotient.out q` the chosen representative of
  the coset `q` and `φ_λ = hK.parameterTwist φ λ`) is `mu`-integrable. The Lebesgue integral in
  `archimedeanIntertwining` is `0` when the integrand is not integrable; this predicate states
  that the integral converges absolutely, so that it is linear in `φ`.

## Statement `SplitBCArchimedeanExpansionStatement`

Hypotheses:

- `K`, `b`, `n`, cuts `c`, chamber weights `e`, `e'` of `c`, parabolic root presentations `r`,
  `r'` of `(P, M)`, `(P', M)` with split tori, the structural hypotheses on `G`, `P`, `M`,
  `N_P`, `N_{P'}`, the subgroup `𝒦` with `hK`, `hK'`, maximal among compact subgroups, `rho`,
  `hsmooth`, `hcalc`, exactly as in `SplitBCIntertwiningInverseStatement` (module
  `Langlands.Global.SplitBCIntertwiningInverseStatement`); `r` and `r'` define the regions where
  `Re λ` is sufficiently regular through `ParabolicRootPresentation.IsRegularParameter`;
- data `D` of the cuspidal spectra of the `GL_m` (`GeneralLinearCuspidalData`, module
  `Langlands.Global.SplitBCGenericParameter`) and irreducible summands `Pi k` of the cuspidal
  spectra of the `GL_{n_k}` (`IsIrreducibleSummand`);
- central split torus data `(T, i, hi, I, eT, hc)` of `G_-` and a closed, nonzero subspace `Pm`
  of `L²` of the positive-central rational quotient of `G_-`, invariant under right translation
  by `G_-(𝔸_K)` and without closed invariant subspaces other than `⊥` and `Pm` (the conditions
  of `IsDiscreteGlobalization`, module `Langlands.Global.SplitBCDiscreteGlobalizationStatement`);
- `φ : G(𝔸_K) → ℂ` automorphic on `N_P(𝔸) M(K) \ G(𝔸)` (`IsAutomorphicFunctionOn` for
  `parabolicQuotientSubgroup`, with `𝒦_∞`-finiteness for the archimedean part of `𝒦`) and
  induced from `(⊗_k Pi k) ⊗ Pm`: `IsInducedFromSlices he` with the tori `(D (c.width k)).T`,
  `(D (c.width k)).i`, the spaces `(Pi k).map (D (c.width k)).space.subtype` and `T`, `i`, `Pm`
  (module `Langlands.Global.SplitBCInducedSlice`);
- Borel measures `mu` on `(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)` and `mu'` on
  `(N_{P'} ∩ N_P)(𝔸_∞) \ N_P(𝔸_∞)`, each invariant under right translation
  (`MeasurePreserving (QuotientIntegration.rightTranslate _ g)` for every `g`) and finite on
  compact sets.

Conclusion: there are `s`, functions `ψ j : G(𝔸_K) → ℂ` and `coeff j : X^*(P) ⊗ ℂ → ℂ`
(`j < s`), a set `Dc`, `s'`, functions `χ l : G(𝔸_K) → ℂ` and
`coeff' j l : X^*(P') ⊗ ℂ → ℂ` (`l < s'`) and a set `Dc'` such that

1. every `coeff j` is meromorphic on `X^*(P) ⊗ ℂ` with domain of holomorphy `Dc`, and every
   `coeff' j l` on `X^*(P') ⊗ ℂ` with domain of holomorphy `Dc'`
   (`IsMeromorphicInCoordinatesOn`, module `Langlands.Analysis.Meromorphic.LinearCoordinates`:
   open dense sets on which the functions are holomorphic, with local denominators);
2. there is `R` such that for every `λ` with `r.IsRegularParameter hA hT R λ` and every `x`,

   `archimedeanIntertwining he he' hK hK' mu φ λ x = finiteHeightFactor he he' hK hK' λ x · ∑_j coeff j λ · ψ j x`;

3. for every `j` there is `R` such that for every `μ ∈ X^*(P') ⊗ ℂ` with
   `r'.IsRegularParameter hA' hT' R μ` and every `x`,

   `IsArchimedeanIntegrable hK' mu' (ψ j) μ x` and

   `archimedeanIntertwining he' he hK' hK mu' (ψ j) μ x = finiteHeightFactor he' he hK' hK μ x · ∑_l coeff' j l μ · χ l x`.

## How the statement renders the archimedean factor

- **Finite components.** The archimedean integral changes only the archimedean components: for
  `n ∈ N_{P'}(𝔸_∞)` the finite component of `n x` is that of `x`. A maximal compact subgroup
  `𝒦` of `G(𝔸_K)` is the product of its archimedean and finite projections (their product is a
  compact subgroup containing `𝒦`), so the heights split as
  `H_P(y) = H_P(y_∞) + H_P(y_f)`. The finite parts of the heights in
  `archimedeanIntertwining` give the factor `m_P(x_f)^λ m_{P'}(x_f)^{-λ'}`, which depends on
  `λ` and on `x`; it is written out as `finiteHeightFactor`, and the coefficients `coeff j` then
  depend on `λ` only. The functions `ψ j` are `P'`-induced at the archimedean places and keep
  the finite components of `φ`, which are `P`-induced. Thus they need not belong
  to `𝒜_{P'}`. The second expansion is stated for them directly.
- **Keeping the multiplicity space.** Write `σ` for the archimedean component of the
  irreducible inducing representation `(⊗_k Pi k) ⊗ Pm` and `V_f` for its finite
  factor. At fixed `x_f` take the normalized Levi restrictions as vectors in the
  automorphic realization of `σ ⊗ V_f`. Varying the archimedean argument gives a
  section for `P(𝔸_∞)` with this multiplicity space. It has only the finite set
  of `𝒦_∞`-types of `φ`, since the finite translations commute with `𝒦_∞`.
  In the compact picture the corresponding part of `Ind_P(σ)` is finite-dimensional
  by admissibility. Choose a basis `f_a` there, independent of `x_f`. The section
  has the form `∑_a f_a ⊗ w_a(x_f)` with smooth finite vectors. Indeed at each
  fixed `x_f`, the finite level of `φ` conjugated by `x_f` and intersected with
  the finite Levi fixes the Levi restrictions. The fixed space in `V_f` is
  finite-dimensional. Evaluation of the Levi functions at the identity now gives
  `φ(g x_f) = ∑_a ℓ_{a,x_f}(f_a(g))`, where `ℓ_{a,x_f}` evaluates a smooth
  `σ`-vector tensored with `w_a(x_f)` in that automorphic realization.
- **Common coefficients.** Choose a basis `f'_b` for the same compact types
  in `Ind_{P'}(σ)`. The archimedean intertwiner acts on the section factor,
  leaving `w_a(x_f)` unchanged. Its matrix entries `J_{ba}(λ)` converge in
  a sufficiently deep chamber and extend meromorphically (Arthur 1989, §1,
  (1.1) and the discussion on pp. 25–27). Use the pairs `(a,b)` to index
  `ψ_{ab}(g x_f) = ℓ_{a,x_f}(f'_b(g))` and their coefficients `J_{ba}(λ)`.
  For the reverse expansion use the evaluations `ℓ_{a,x_f}(f_c(g))` of
  source basis vectors and the reverse matrix entries, with zeros for
  unrelated indices. The dependence on `x_f` stays in the functions, so
  both sets of meromorphic coefficients are common to all finite arguments.
- **Absolute convergence in the second expansion.** The conclusion is existential, and without
  the integrability clause of item 3 it would not exclude functions `ψ j` whose integrals
  diverge (and are then `0` as Lebesgue integrals), which cannot be used to compose the two
  operators. With it, for `λ` and `μ` in the two regions, the operator from `P'` back to `P` at
  `μ`, applied to `J_∞(λ)φ`, is `∑_j coeff j λ · J'_∞(μ)(ψ j)` up to the height factors, which
  is how the two expansions are composed (module
  `Langlands.Global.SplitBCGlobalNormalizationIdentityStatement`). The functions `ψ j` built from
  the basis vectors are left invariant under `N_{P'}(𝔸_∞)` and `P'`-induced at the archimedean
  places, so their integrands are continuous functions of the coset and the integrals converge
  absolutely for `Re μ` sufficiently regular, at every `x`.
- **Measures.** Right-invariant Borel measures on the quotient of the real unipotent group
  `N_{P'}(𝔸_∞)` by its closed subgroup `(N_P ∩ N_{P'})(𝔸_∞)` that are finite on compact sets are
  nonnegative multiples of a fixed nonzero invariant measure. Scaling the
  coefficients accordingly also covers the zero measure in either direction.

## Sources

- J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 85–86: the factorization
  (2.3.13)–(2.3.14) of the global intertwining operator and the product formula (2.3.15) at the
  archimedean places, attributed to [A7, Theorem 2.1(R2)] and [A7, Appendix, Proposition 3.1]
  (J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal. 84
  (1989)).
