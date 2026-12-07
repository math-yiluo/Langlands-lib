# Local finiteness on a finite central covering

The main system `Ξ_main` of Bernstein–Lapid, Theorem 7.2, is formulated on a finite central
covering `π : E → G(𝔸)` over a number field. The linear formulation is
`Langlands.Global.UniformGrowthLocalFinitenessStatement`, with the fixed growth exponent and
neighbourhood in the form used in §7.6. The covering data use the rational lift and the
unipotent lifts of Mœglin–Waldspurger I.1.3.

## Operators and equations

All definitions are in `Langlands.Covering.CentralCover`.

- `IsCoverTestFunction π h` requires a continuous compactly supported function with
  plot-smooth archimedean slices and left and right invariance at finite level. Intersecting the
  two finite-level subgroups gives a single subgroup of bi-invariance. This is the covering
  version of the test functions used in Bernstein–Lapid §3.1 and §7.2.
- `IsFiniteCentralCovering.locallyCompactSpace` transfers local compactness from the adelic
  group. In the proof, a covering chart gives a homeomorphism between open subspaces. A compact
  neighbourhood inside the source subspace maps by the open inclusion to a compact
  neighbourhood in `E`. `coverHaarMeasure` uses this local compactness to take left Haar
  measure for the Borel space of `E`. `coverRightConvolution hπ h f x` is
  `∫_E h(g) f(xg) dg` for this Haar measure.
- `coverSubgroupConstantTerm j jH f x` integrates `f(jH(h)x)` over the rational quotient of
  the adelic image of the closed immersion `j`. It uses the same normalized quotient Haar
  measure and choice of representative `h` as
  `Langlands.Global.AdelicGroupPoints.subgroupConstantTerm`. In the system, the image of `j`
  is an adelic unipotent radical, and `jH` agrees with `σ` on the rational points.
  The integrand is independent of the representative for the left `σ(G(F))`-invariant
  functions used in the statement.
- `IsCoverTranslationPolynomialSolution a D f` says that `∑ₖ Dₖ f(aᵏx) = 0` for every `x ∈ E`.
  The normalized operator `T_a` of Bernstein–Lapid (6.2) is a nonzero scalar times this left
  translation operator. Substitution of that scalar in the polynomial, and division by its
  leading coefficient, preserve monicity, degree and holomorphic dependence.

`LocalFinitenessCoverData` retains `IsLocalFinitenessGroupData` for the base group. The pair
`iT, ν` fixes the standard-parabolic convention and the simple roots. For each simple root
`α`, `u α` presents the unipotent radical of the corresponding maximal standard parabolic.
The lift `unipotentLift α` is continuous, projects to the subgroup inclusion, and agrees with
the rational lift `σ`. A single continuous homomorphism `torusLift` lifts the positive real
subgroup of `T(𝔸)` via `iT`. Its values at `t α` and `z j` supply the translation elements
`a α` and `central j`. Thus the inequalities for the `a α` and the basis condition for the
`z j` are the same conditions on their projections as in the linear system.

`CoverLocalFinitenessData E Δ r n W` parametrizes the coefficients of `Ξ_main` over
`W ⊆ ℂⁿ`. Each convolution kernel is a finite sum of fixed test functions with scalar
holomorphic coefficients. `IsAdmissible` also requires the holomorphic scalar eigenvalues
to have no common zero. All difference polynomials are monic, have the indicated constant
degree, and have holomorphic coefficients. The central polynomials additionally have
nowhere-zero constant coefficient.

For `f` the function of a vector in the uniform-growth space,
`CoverLocalFinitenessData.solutions` imposes the convolution eigenvalue equations on `f`,
the difference equations for `a α` on the corresponding constant terms of `f`, and the
difference equations for `central j` on `f`. This is the pointwise system of §7.2 on the
rational quotient of the covering.

## `CoverLocalFinitenessStatement`

Assume `G` is connected reductive, `iT` is a maximal split torus, and `ν` is generic.
Take a finite central covering with a rational lift, a `LocalFinitenessCoverData` for it,
and admissible analytic data over `W`. The statement quantifies over each compact
finite-level subgroup `L` of `E` and each `s₀ ∈ W`. There are an open neighbourhood `U` of
`s₀` in `W` and a threshold `R₀` such that for every `R ≥ R₀` the solutions in
`UniformGrowthFrechetSpace … R L` are of finite type on `U`. In `IsFiniteTypeOn`, this
means that the solution sets on `U` are contained in the ranges of a holomorphic family
of injective linear maps from one `ℂᵐ` into that uniform-growth space.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), 187–234. Literature ID
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`, SHA-256
  `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
  See §3.1, p. 192 for test functions, (6.2), p. 201 for the normalized translation,
  Theorem 7.2, pp. 211–212 for the system and conclusion, and §§7.6–7.7, pp. 219–221
  for the proof on fixed-growth spaces and the central equations.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
  I.1.3 (1)–(4), pp. 3–4. Literature ID `moeglin-waldspurger-1995-hypotheses-notation`,
  SHA-256 `f629f59c8774b80b155f60ef935ceccd4c5c5c1e87a1ea793baec0875749e770`.
