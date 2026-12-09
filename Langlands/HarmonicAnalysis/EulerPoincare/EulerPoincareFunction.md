# The Euler–Poincaré function on `M_m(D)` and its elliptic orbital integrals

Let `K` be a nonarchimedean local field, `D` a finite-dimensional central division algebra over
`K` of reduced degree `d`, and `e : B ≃ₐ[K] M_m(D)` an algebra isomorphism, so that `B` has
reduced degree `n = m d`. For a finite set `T ⊆ ℤ` let `𝔄_T = parahoricOrder K D m T` be the
parahoric order of matrices stabilizing the standard lattices `Λ_s` (`s ∈ T`) of `D^m`, and
`P_T = parahoricUnits K D m T` the subgroup of `GL_m(D)` fixing each lattice `Λ_s`, `s ∈ T`
(the parahoric subgroup; `Langlands.Algebra.DivisionParahoric`).
The types `T` run over `cyclicTypes m`, the nonempty subsets of `{0, …, m-1}`
(`Langlands.Algebra.DivisionStableLatticeChains`).

For a measure `μ` on `Bˣ` this module defines the function

  `f = ∑_T (-1)^{|T|-1} / (n μ(P_T)) · 1_{e⁻¹ 𝔄_T}`

on `B`, with the exact coefficient `(-1)^{|T|-1} / (n · μ(P_T))`.

The group Euler–Poincaré function is the precedent (R. Kottwitz, *Tamagawa numbers*, Ann. of
Math. 127 (1988), §2, printed pp. 634–635; P. Schneider and U. Stuhler, *Representation theory and
sheaves on the Bruhat–Tits building*, Publ. Math. IHÉS 85 (1997), §III.4, printed pp. 135–137 and
140–141). There, a signed sum runs over the facets of the building modulo the group, and the term
of a facet is built from its compact stabilizer and the orientation character of that stabilizer,
weighted by the inverse volume of the stabilizer. The function here is a Lie-algebra analogue
with its own normalization: the sum runs over the facets `T` of one alcove, and each term is the
indicator of the order `𝔄_T` weighted by the inverse volume of the subgroup `P_T` fixing each
lattice of the chain (not of the full stabilizer of the facet), with the factor `1/n` and no
orientation character.

The module computes `f(0)` for the reduced-trace Haar measure, and the orbital integral of `f`
at `s Y` (`s ∈ Kˣ`) under the following hypotheses: the orbit map `C g ↦ g⁻¹ Y g` of `Y` is a
closed embedding, where `C` is the centralizer of `Y` in `Bˣ`; the degrees `deg = matDeg ∘ φ` of
the elements of `C` are the multiples of a positive integer `h`, which is attained; the
degree-zero part of `C` is compact; and `e(s Y)` maps some lattice of `D^m` into itself. The
integral is computed by unfolding over one period `[0, h)` of the degree. The last hypothesis
cannot be dropped: for `K = D = B = ℚ_p`, `m = 1`, `Y = p⁻¹` and `s = 1`, the other hypotheses
hold with `h = n = 1`, but `f` is supported on `ℤ_p` and the orbital integral vanishes.

## Statements

All declarations are in the namespace `Langlands.HarmonicAnalysis.EulerPoincare`.

- `algUnitsEquiv K D e : Bˣ ≃* GL_m(D)`: the isomorphism of unit groups induced by `e`, with
  `algUnitsEquiv_apply : (algUnitsEquiv K D e g : M_m(D)) = e g`.
- `algEquiv_smul_conj`: `e(s (g⁻¹ Y g)) = φ(g)⁻¹ e(s Y) φ(g)` for `s ∈ Kˣ`, `Y ∈ B`, `g ∈ Bˣ`, where
  `φ = algUnitsEquiv K D e`.
- `continuous_algUnitsEquiv`, `continuous_algUnitsEquiv_symm`: `φ` and its inverse are continuous
  for the module topologies on `B` and `D`.
- `algParahoricOrder K D e T`: the additive subgroup `e⁻¹ 𝔄_T` of `B`; `mem_algParahoricOrder`,
  `isOpen_algParahoricOrder`, and `isCompact_algParahoricOrder` for nonempty `T`.
- `nonempty_of_mem_cyclicTypes`, `subset_of_mem_cyclicTypes`: each `T ∈ cyclicTypes m` is nonempty
  and contained in `{0, …, m-1}`.
- `eulerPoincareCoeff K D μ e T = (-1)^{|T|-1} / (n · μ(φ⁻¹ P_T))` (a complex number, with
  `μ(·)` the real-valued measure `μ.real`).
- `eulerPoincareFunction K D μ e : SchwartzBruhat B`: the function `f` above, with
  `eulerPoincareFunction_mem` its membership in the Schwartz–Bruhat space,
  `eulerPoincareFunction_apply`: `f(X) = ∑_T` (`eulerPoincareCoeff` if `X ∈ e⁻¹ 𝔄_T`, else `0`),
  and `eulerPoincareFunction_zero`: `f(0) = ∑_T eulerPoincareCoeff K D μ e T`.
- `eulerPoincareFunction_zero_eq`: for `m > 0`, an additive character `ψ` of `K`, `B` central
  simple, and `μ = reducedTraceUnitHaar K B ψ` the Haar measure on `Bˣ` attached to the
  reduced-trace self-dual measure,
  `f(0) = (-1)^{m-1} · eulerPoincareConstant q c n`, where `q` is the order of the residue field
  of `K` and `c = additiveConductorExp ψ`. Here
  `eulerPoincareConstant q c n = q^{n(n+1)/2} √(q^{-c n²}) / (n (q^n - 1))`
  (`Langlands.HarmonicAnalysis.EulerPoincare.ParahoricVolume`).
- `isCompact_setOf_conj_mem_parahoricOrder`: let `m > 0`, let the orbit map
  `orbitalPoint Y : C \ Bˣ → B` of `Y` be a closed embedding, `C = conjugationCentralizer Y`, and
  let `deg = matDeg ∘ φ` satisfy: `h > 0` divides `deg c` for every `c ∈ C`, some `c₁ ∈ C` has
  `deg c₁ = h`, and `{c ∈ C | deg c = 0}` is compact. Then for `s ∈ Kˣ`, nonempty `T` and integers
  `a, b`, the set of `g ∈ Bˣ` with `φ(g)⁻¹ e(s Y) φ(g) ∈ 𝔄_T` and `deg g ∈ [a, b]` is compact.
- `measureReal_mul_integral_orbitalIntegrand_eulerPoincareFunction`: under the same hypotheses,
  for a Haar measure `μ_G` on `Bˣ`, left and right invariant measure `μ_C` on `C`, a quotient
  measure `ν` on `C \ Bˣ` compatible with them (`IsCompatible`), and `s ∈ Kˣ` such that `e(s Y)`
  maps some lattice `L` of `D^m` into itself (`IsLattice K D m L ∧ latMap m (e (s • Y)) L ≤ L`),

    `(μ_C.real {c ∈ C | deg c = 0} : ℂ) · ∫_{C \ Bˣ} f(s g⁻¹ Y g) dν = h / n`,

  where `f = eulerPoincareFunction K D μ_G e` and the integrand is the orbital integrand of the
  dilation `scalarDilation s⁻¹ f`, `X ↦ f(s X)`. The integral is the total Bochner integral and
  `μ_C.real` is the real-valued measure, so the factor is the usual volume of the compact set
  `C₀ = {c ∈ C | deg c = 0}` when `μ_C(C₀)` is finite, as it is for a Haar measure on `C`, and
  `0` when `μ_C(C₀) = ∞`.

## Proofs

`algUnitsEquiv` is `Units.mapEquiv` of `e` as a multiplicative equivalence; its continuity, and
that of its inverse, is `Continuous.units_map` applied to the homeomorphism
`algEquivHomeomorph K D e` (`Langlands.HarmonicAnalysis.EulerPoincare.MatrixLatticeVolume`) and
its inverse. `algEquiv_smul_conj` moves the scalar `s` inside the product, applies `e`
multiplicatively, and uses `φ(g⁻¹) = φ(g)⁻¹`.

`e⁻¹ 𝔄_T` is the preimage of `𝔄_T` under the homeomorphism `algEquivHomeomorph K D e`; it is open
since `𝔄_T` is open (`isOpen_parahoricOrder`) and compact for nonempty `T`
(`isCompact_parahoricOrder`). The function `f` is a finite linear combination of indicators of
compact open subgroups, so it is a Schwartz–Bruhat function
(`Langlands.HarmonicAnalysis.indicator_one_mem_schwartzBruhatSubmodule`). Since `0` lies in every
`e⁻¹ 𝔄_T`, `f(0)` is the sum of the coefficients. For `eulerPoincareFunction_zero_eq`, this sum is
`(1/n) ∑_T (-1)^{|T|-1} / μ(φ⁻¹ P_T)`, which `sum_cyclicTypes_div_measureReal_div` (in
`ParahoricVolume`) evaluates, cast from `ℝ` to `ℂ`.

For the compactness statement, the set `Q ⊆ C \ Bˣ` of cosets `C g` with `s g⁻¹ Y g ∈ e⁻¹ 𝔄_T` is
the preimage, under the closed embedding `orbitalPoint Y`, of the compact set
`{X ∈ B | s X ∈ e⁻¹ 𝔄_T}` (the image of a compact set under the homeomorphism `X ↦ s⁻¹ X`), hence
compact. `exists_isCompact_window` (`Langlands.HarmonicAnalysis.UnitConjugation.DegreeWindowUnfolding`)
gives a compact `Ω ⊆ Bˣ` containing all `g` with `C g ∈ Q` and `deg g ∈ [a, b]`; the degree is
continuous because it is locally constant (`isLocallyConstant_matDeg_comp`) and multiplicative
(`matDeg_mul`). The set in question is a closed subset of `Ω`: `g ↦ φ(g)⁻¹ e(s Y) φ(g)` is
continuous and `𝔄_T` is closed, and `deg⁻¹ [a, b]` is closed since `ℤ` is discrete; its elements
lie in `Ω` by `orbitalPoint_mk` and `algEquiv_smul_conj`.

For the orbital integral, `measureReal_mul_integral_orbitalIntegrand` (`DegreeWindowUnfolding`)
gives

  `(μ_C.real C₀ : ℂ) ∫_{C \ Bˣ} f(s g⁻¹ Y g) dν = ∫_{deg g ∈ [0, h)} f(s g⁻¹ Y g) dμ_G(g)`.

Let `X_{T,j}` be the set of `g` with `φ(g)⁻¹ Y' φ(g) ∈ 𝔄_T` and `deg g = j`, where
`Y' = e(s Y)`. Pointwise, the integrand on the right is
`∑_{j ∈ [0, h)} ∑_T c_T 1_{X_{T,j}}`, with `c_T = eulerPoincareCoeff K D μ_G e T`: for given `g`
only `j = deg g` contributes, and `s g⁻¹ Y g ∈ e⁻¹ 𝔄_T` exactly when `φ(g)⁻¹ Y' φ(g) ∈ 𝔄_T`
(`algEquiv_smul_conj`). Each `X_{T,j}` is open, and compact by the previous statement, so each
indicator is integrable and the integral is `∑_j ∑_T c_T μ_G(X_{T,j})`.

By `finite_stableChains` the cyclic chains of `Y'`-stable lattices of type `T` and degree `j` are
finite in number, and by `measure_setOf_conj_mem_parahoricOrder`
(`Langlands.Algebra.DivisionParahoricCounting`)
`μ_G(X_{T,j}) = N_{T,j} · μ_G(φ⁻¹ P_T)`, where `N_{T,j}` is their number. The set `φ⁻¹ P_T` is open
and nonempty, and compact (the image of `P_T` under `φ⁻¹`, by `isCompact_parahoricUnits`), so its
measure is positive and finite; hence `c_T μ_G(X_{T,j}) = (-1)^{|T|-1} N_{T,j} / n`. For each `j`,
`∑_T (-1)^{|T|-1} N_{T,j} = 1` by `sum_ncard_stableChains`
(`Langlands.Algebra.DivisionStableLatticeChains`), whose hypotheses are the given stable lattice
and the finiteness of the `Y'`-stable lattices with index in `[j, j + m)`; the latter is
`finite_setOf_stableLattice` applied to the compact set of conjugators of type `{0}` with degree
in `[j, j + m - 1]`. Summing over the `h` values `j ∈ [0, h)` gives `h / n`.
