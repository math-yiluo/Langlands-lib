# Approximation of the constant term of Eisenstein series by weak constant terms on cones

The theorem `eisensteinConstantTermWeakApproximation` proves the Library statement
`EisensteinConstantTermWeakApproximationStatement`
(`AdelicEisensteinConstantTermWeakApproximationStatement`). The file states no new
proposition. Besides the main theorem it contains two public conditional theorems,
`eisensteinConstantTermWeakApproximation_of_imaginaryAxisHolomorphy` and
`eisensteinConstantTermWeakApproximation_of_uniformAsymptotics`, and two private
intermediate theorems used only in their proofs.

## Statement

`EisensteinConstantTermWeakApproximationStatement` has the following data and hypotheses:

- a number field `F` and a connected reductive group `G` over `F`;
- a parabolic subgroup `p : P ⟶ G` (a closed immersion) with Levi subgroup
  `l : M ⟶ P`, geometric unipotent radical `iU : U ⟶ P`, split component
  `a : A ⟶ M` and root presentation `r`, with `A` and the torus of `r` split;
- a subgroup `K` of `G(𝔸)` that is **maximal compact**
  (`IsMaximalCompactSubgroup F G K`) and **Iwasawa for `P`**
  (`hK : IsIwasawaCompact p K`, that is `P(𝔸)K = G(𝔸)`);
- a matrix representation `rho` of `G` that is a closed embedding, smoothness
  `hsmooth` of `G` of relative dimension `d`, a differential commutator `hcalc`,
  and a square-integrable induced form `φ` on `P` for `K`
  (`IsSquareIntegrableInducedForm`);
- a function `E` of the complex parameters of `P` and of `g ∈ G(𝔸)` and a set `D`
  containing every imaginary parameter, such that `λ ↦ E(λ)(g)` is meromorphic in
  linear coordinates on `D` for every `g`, and `E(λ)` equals the Eisenstein series
  of `φ` (`hK.eisensteinSeries φ λ`) at every `R`-regular parameter, for some `R`;
- real linear coordinates `e : ℝⁿ ≃ X^*(P) ⊗ ℝ` and a compact set `C ⊆ ℝⁿ`;
- an algebraic Siegel setup `(T, i, ν, T₀, j)` such that `K` is **Iwasawa for its
  minimal standard parabolic** `Standard.parabolicHom i ν ∅`;
- a set `J` of simple roots with some simple root not in `J` (so `Q = Q_J` is a
  proper standard parabolic) such that `K` is **Iwasawa for `Q`**
  (`hKQ : IsIwasawaCompact (Standard.parabolicHom i ν J) K`);
- an aperture `δ > 0`, a threshold `t` and a compact set `Ω ⊆ G(𝔸)`.

So `K` is maximal compact and Iwasawa for three parabolics: `P`, the minimal
standard parabolic of the setup, and `Q`. The conclusion is that there are `ε > 0`,
`m`, `B` and finitely many `(c_q, V_q, L_q, Φ_q)`, with `c_q : ℝⁿ → ℂ` smooth, `L_q` a
surjective real linear map from a subspace `V_q ⊆ ℝⁿ` onto `X^*(Q) ⊗ ℝ`, and
`Φ_q(x, g)` continuous in `x`, such that

- `Φ_q(x + v, g)` is the `H_Q`-height power of `i L_q(v)` at `g` times `Φ_q(x, g)` for
  `v ∈ V_q` (`hKQ.heightPower`);
- \(\|\Phi_q(x, z b \omega)\| \le B \sqrt{\mathrm{siegelModulus}(b)}\,
  \sigma(z b \omega)^m\) for `x ∈ C`, `z` in the canonical split-centre subgroup,
  `b` in the weak simple-root chamber of threshold `t` and `ω ∈ Ω`
  (`σ = adelicLogHeight`);
- for the same `x`, `z`, `b`, `ω` and every `R` with `|log |β(b)|| ≤ R` for all
  simple roots `β` and `δ R ≤ log |α(b)|` for all simple roots `α ∉ J`, the
  constant term along the unipotent radical `Standard.unipotentHom i ν J` of `Q`
  (`subgroupConstantTerm`) satisfies
  \(\|E(i e(x))_Q(z b \omega) - \sum_q c_q(x)\,\Phi_q(x, z b \omega)\| \le
  B \sqrt{\mathrm{siegelModulus}(b)}\, e^{-\varepsilon R}\).

Here `siegelModulus(b)` is the Siegel modulus at the positive torus point `b`, a
point-dependent factor distinct from the aperture `δ`. The statement asserts the
existence of such a family; it does not identify it with Delorme's weak constant term.

## Proof

The proof composes Library theorems; every step is a single application.

1. **Assembly.** `eisensteinConstantTermWeakApproximationAssembly`
   (`AdelicEisensteinConstantTermWeakApproximationAssembly`) proves that four
   statements imply `EisensteinConstantTermWeakApproximationStatement`: the
   intertwining square-integrable expansion, the continuation of Eisenstein series
   near the imaginary axis (`EisensteinImaginaryContinuationStatement`), the uniform
   Siegel bound on the values of the continued Eisenstein series
   (`EisensteinUniformTemperednessStatement`) and the joint root-hyperplane form.
   Three are supplied by `intertwiningSquareIntegrableExpansion`,
   `eisensteinUniformTemperedness` and `eisensteinJointRootHyperplane`.
2. **Imaginary continuation from Proposition 6.**
   `eisensteinImaginaryContinuationBridge` derives
   `EisensteinImaginaryContinuationStatement` from the meromorphic continuation
   `eisensteinMeromorphicContinuation`, Lapid's Proposition 6
   (`EisensteinImaginaryAxisHolomorphyStatement`: the continuation agrees with one
   whose domain of holomorphy is open dense and contains the imaginary parameters)
   and the absolute convergence `eisensteinAbsoluteConvergence`. Steps 1 and 2 form
   the public theorem `eisensteinConstantTermWeakApproximation_of_imaginaryAxisHolomorphy`,
   whose only hypothesis is Proposition 6.
3. **Proposition 6 from Proposition 2** (private theorem
   `eisensteinImaginaryAxisHolomorphy_of_localWavePacketInnerProduct`).
   `eisensteinImaginaryAxisHolomorphyReduction` derives Proposition 6 from
   `eisensteinJointRootHyperplane`, the bound of Lapid's Lemma 10 for bounded wave
   packets and `iwasawaCompatibleMeasureExistence`. The Lemma 10 bound is
   `boundedWavePacketNormBound_of_local`, applied to `inducedInnerProductSesquilinear`
   and to the smooth case given by `localWavePacketNormBoundReduction` from Lapid's
   Proposition 2 for smooth wave packets (`LocalWavePacketInnerProductStatement`),
   `intertwiningSquareIntegrableExpansion`, `intertwiningImaginaryUnitarity` and
   `inducedInnerProductGram`.
4. **Proposition 2 from Proposition 1** (private theorem
   `localWavePacketInnerProduct_of_uniformAsymptotics`).
   `localWavePacketInnerProduct_of_standardInputs` derives
   `LocalWavePacketInnerProductStatement` from
   `LocalTruncatedEisensteinFamilyUniformInnerProductStatement`,
   `wavePacketMainTermLimit`, `eisensteinPointwiseContinuation`,
   `eisensteinJointRootHyperplane`, `intertwiningSquareIntegrableExpansion` and
   `truncatedWavePacketStandardization`. The first input is
   `localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics` applied to
   `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (Lapid's
   Proposition 1 for holomorphic families, uniformly in the central parameter).
   Steps 1–4 form the public theorem
   `eisensteinConstantTermWeakApproximation_of_uniformAsymptotics`, whose only
   hypothesis is that statement.
5. **Proposition 1.** `localTruncatedEisensteinFamilyUniformAsymptotics`
   (`AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof`) proves
   `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`; applying the theorem of
   step 4 to it gives `eisensteinConstantTermWeakApproximation`.

[Statement](AdelicEisensteinConstantTermWeakApproximationStatement.md) ·
[Assembly](AdelicEisensteinConstantTermWeakApproximationAssembly.md) ·
[Proposition 6 reduction](AdelicEisensteinImaginaryHolomorphyReduction.md) ·
[Proposition 1](AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof.md)

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107,
  registered as `delorme-2023-spectral-theorem-langlands`: the relative Eisenstein
  series (4.1) and the weak constant term (4.3), §4.1, p. 16; the exponents (4.4) and
  Proposition 4.1, p. 17; Lemmas 5.1, 5.2 and 5.3 with their proofs, §5.1,
  pp. 18–20. The statement proved here is the estimate for the difference of the
  ordinary and the weak constant term in the proof of Lemma 5.1, carried out for
  Eisenstein series at imaginary parameters as in the proof of Lemma 5.3, with the
  passage to the cone of Lemma 5.2. The continuation of the Eisenstein series near the
  imaginary axis, needed to evaluate them at imaginary parameters, is taken here from
  Lapid's Proposition 6.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
  series*, in *On Certain L-Functions*, Clay Math. Proc. 13 (2011), pp. 309–331,
  registered as `lapid-2011-asymptotic-inner-product-truncated-eisenstein`:
  Proposition 1 (§3, p. 313, proved through p. 325), Proposition 2 (p. 314), and
  Lemma 10 and Proposition 6 (pp. 328–330), which give the chain of steps 3–5.
