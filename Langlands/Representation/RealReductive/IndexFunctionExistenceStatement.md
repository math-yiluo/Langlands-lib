# Existence of index functions

Module `Langlands.Representation.RealReductive.IndexFunctionExistenceStatement`, statement
`Langlands.RealReductive.IndexFunctionExistenceStatement`. Nothing is proved here.

An index function is a smooth, compactly supported, bi-`K`-finite function on `G` whose
trace on every admissible representation of finite length is the Dolbeault index
`I(V; E)` of a Hermitian grading. This statement asserts that index functions exist, with
support in any given neighbourhood of `K`. It is clause (i) of `IndexFunctionStatement`
alone, without the orbital integrals.

## Statement

Assume that `G` is the group of real points of a connected reductive group over `ℝ`
(`R.IsConnectedRealPoints`), that `G` is connected as a topological space, and that
`⁰G = G` (`R.zeroGroup = ⊤`). Let `K = R.maximalCompact`, and let

- `Hg : HermitianGrading R.harishChandraPair` be a Hermitian grading
  `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻`;
- `E` be a finite-dimensional complex vector space with a representation `σK` of `K` and
  `σ : 𝔨_ℂ → End E` with `R.IsKTypeDifferential σK σ` (module
  `Langlands.Representation.RealReductive.IndexDensity`);
- `μ` be a Haar measure on `⁰G = G`, and `W` a neighbourhood of `K` in `G`.

Then there is `f : G → ℂ` such that

- `f` is smooth for the charted structure `R.expChartedSpace`, has compact support, and
  `tsupport f ⊆ W`;
- `f` is bi-`K`-finite: the functions `g ↦ f(k₁ g k₂)`, `k₁, k₂ ∈ K`, span a finitely
  generated `ℂ`-module;
- for every admissible Hilbert representation `V` of `G` whose Harish-Chandra module
  `(ρ, dπ)` has finite length, `HasTraceOn V.action R.zeroGroup μ f I`, with
  `I = Hg.dolbeaultIndex ρ dπ σK σ = ∑_q (−1)^q dim Hom_K(Λ^q 𝔭⁻ ⊗ E, V_K)`. That is,
  `π(f) = ∫_G f(g) π(g) dμ(g)` is trace class with trace `I(V; E)`.

The binders, the smoothness, the support and the bi-`K`-finiteness are written as in
`EulerPoincareOrbitalStatement` and `IndexFunctionStatement`.

## Scope

The hypotheses on `G` are those of `IndexFunctionStatement`. The groups `U(p, q)` satisfy
them with the grading `H = diag(½ 1_p, −½ 1_q)`. `E` is a representation of `K` only and
need not be irreducible. The support condition `tsupport f ⊆ W` is the one of
`EulerPoincareOrbitalStatement`.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  607–616. §2, p. 609: the measure `ϕ_{P,γ}` and its trace
  `I(π; P, γ) = tr π(conj ϕ_{P,γ})`, where `π(conj ϕ) = ∫_K π(k) conj χ_{P,γ}(k) dk`.
  p. 610: Proposition 2 (`I(π; P, γ) = 0` off one infinitesimal character). §3,
  pp. 610–611: Arthur's multipliers, Proposition 4 (for a `K`-finite measure `ϕ` on `K` and
  a multiplier `φ̂` that is the transform of a smooth, compactly supported, Weyl-invariant
  density on the Cartan space, a function `f ∈ C_c^∞(G, K)` with `π(f) = φ̂(ν_π) π(ϕ)` for
  irreducible admissible `π`), and Proposition 5 (`tr π(conj f_{P,γ}) = I(π; P, γ)` for
  admissible `π` of finite length). Labesse conjugates the measure and the test function in
  the trace. The `f` of the Lean statement is already in the convention that integrates
  `f(g) π(g)`: it plays the part of `conj f_{P,γ}`, and `φ_E` that of `conj χ_{P,γ}`. The
  statement is Proposition 5 in the Dolbeault form of the index. For the chamber `P_n` of
  the roots in `𝔭⁺` and the genuine coefficient `γ = E ⊗ e^{−ρ_n}` on the spin double
  cover `K̃` (`ρ_n` half the sum of `P_n`), Labesse's printed half-spin character on the
  inverse image of a maximal torus (p. 609) gives `[S⁺] − [S⁻] = e^{ρ_n} ∑_i (−1)^i
  [Λ^i 𝔭⁻]` on `K̃`, so `I(π; P_n, γ) = I(V; E)` with no sign, for the half-spin labels
  fixed by the printed product. With the even and odd labels of `Λ 𝔭⁺` (Labesse's adjacent
  exterior display read with the grading's `𝔭⁺`), the index carries the factor
  `(−1)^{dim 𝔭⁻}`. The derivation is in the Markdown of
  `Langlands.Representation.RealReductive.IndexDensity`. Source ID
  `labesse-1991-pseudo-coefficients-tres-cuspidaux`.
- The statement is item S10.5‴ (X5) of the design note
  `notes/representation/real-reductive-groups-design.md`; its derivation is item X6 there.

## Derivation

The route of the design note (S10.5‴, X6) derives this statement from
`RegularizedMeasureExistenceStatement`, `IndexMeasureTraceStatement`, `IndexDensityStatement`
and `DolbeaultCasimirVanishingStatement` (module
`Langlands.Representation.Archimedean.DolbeaultCasimirVanishingStatement`).

1. Choose a basis `Y` of `𝔤` that is orthonormal for the trace form `R.lieTraceForm` and
   adapted to `𝔤 = 𝔨₀ ⊕ 𝔭` (`exists_adapted_orthonormal_basis`, module
   `Langlands.Representation.RealReductive.CasimirElement`), and let `Ω = R.casimir Y s`.
2. Assume first that `E` is irreducible. The Casimir data `(a, b) = (s_j (1 ⊗ Y_j),
   1 ⊗ Y_j)_j` are symmetric, invariant and `K`-invariant, and the Casimir operator they
   define on `V` is `dπ(Ω)`. Its `𝔨`-part `casimirKPart a b = Ω_𝔨 − Z ∈ U(𝔨_ℂ)` (module
   `Langlands.Representation.Archimedean.HermitianGrading`) acts on `E` through `σ` by an
   operator commuting with `σ_K`, hence by a scalar `c_E` (Schur).
3. On an admissible `V` with irreducible Harish-Chandra module on which `dπ(Ω)` is a scalar
   `c' ≠ c_E`, the operator `dπ(Ω) − c_E` is bijective, so
   `DolbeaultCasimirVanishingStatement` gives `I(V; E) = 0`. By
   `IndexMeasureTraceStatement`, the trace of `φ_E dk` on `V` is `I(V; E) = 0`.
4. `φ_E` is continuous, a class function and `K`-finite on `K` (`IndexDensityStatement`,
   (b)–(d)). So `RegularizedMeasureExistenceStatement` applies to `φ_E` and `c = c_E` and
   gives `f`, smooth, compactly supported, bi-`K`-finite, with support in `W`, whose trace
   on every admissible `V` of finite length is that of `φ_E dk`, which is `I(V; E)` by
   `IndexMeasureTraceStatement`. The value is unique because the trace of a trace class
   operator is.
5. A finite-dimensional continuous representation of the compact group `K` is a direct sum
   of irreducible ones `E_j`, with differentials `σ_j`. Then `φ_E = ∑_j φ_{E_j}`, and
   `I(V; E) = ∑_j I(V; E_j)` because the cochain spaces are additive in `E`. Put
   `f = ∑_j f_j` with each `f_j` given by step 4 for `E_j` and the same `W`; the sum is
   again smooth, compactly supported, bi-`K`-finite and supported in `W`.

The part of Labesse's Proposition 2 used is only the vanishing of the index off one value
of the Casimir element, not off one infinitesimal character.

## Use

`IndexFunctionReductionStatement` takes this statement as a hypothesis and adds the orbital
integrals of `IndexFunctionStatement`. The Lean declaration
`HarrisKottwitzIndexRealTestsStatement` (module
`Langlands.Shimura.PEL.HarrisKottwitzIndexRealTests`) quantifies over functions with
prescribed orbital and trace properties; the construction proposed in its accompanying
Markdown takes an index function as Kottwitz's real test function `f₁` for the Harris
group.
