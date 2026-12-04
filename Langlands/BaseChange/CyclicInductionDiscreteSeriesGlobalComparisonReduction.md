# The trace identity at a globalizing place from the Galois-averaged identity

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonReduction` proves
that the trace identity of Henniart–Herb, §§8.2–8.11 and Lemma 8.13, in the form
`CyclicInductionDiscreteSeriesGlobalComparisonStatement`, follows from three statements: the
Galois-averaged identity at the globalizing place, the invariance of traces under Galois
conjugation on matching tests (§4.4, Remark 2), and the local nonvanishing of §8.12. The regular
transfer of Theorem 3.8 (ii) enters through its proof in the Library. The module also proves
that `κ`-matching is unchanged when the Haar measures and the test functions are rescaled
compatibly.

## Statement

`CyclicInductionDiscreteSeriesGlobalComparisonFromSpectralStatement.{u, v, uV, uW}` is the
implication

```
CyclicInductionDiscreteSeriesSpectralComparisonStatement.{u, v, uV, uW} →
  CyclicInductionGaloisTraceInvarianceStatement.{u, v, uW} →
  CyclicInductionDiscreteSeriesTraceNonvanishingStatement.{u, v, uW} →
  CyclicInductionDiscreteSeriesGlobalComparisonStatement.{u, v, uV, uW}
```

The universes are those of the base field `F` (`u`), the extension field `E` (`v`), the space
of the representation `π` of `GL_{md}(F)` (`uV`) and the space of the discrete series `τ` of
`GL_m(E)` (`uW`). The theorem `cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral`
proves the implication at all four universe parameters, using only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

The four propositions are in the Library, in the modules of the same names under
`Langlands.BaseChange`:

- `CyclicInductionDiscreteSeriesSpectralComparisonStatement`: under the hypotheses of the
  global comparison statement there are Haar measures `μG₀` on `GL_{md}(F)` and `μH₀` on
  `GL_m(E)` and admissibility witnesses `hτσ j` of the conjugates `τ ∘ GL_m(σ₀^j)`,
  `j : Fin d`, such that, writing
  `Σ(f) = ∑ j : Fin d, Character.distribution μH₀ (τ ∘ GL_m(σ₀^j)) (hτσ j) f`, either there
  are an irreducible, unitarizable, generic admissible `π` of `GL_{md}(F)` on `V : Type uV`, a
  `κ`-intertwiner `A` and a constant `c` with
  `Σ(f) = c * twistedDistribution μG₀ π hπ A φ'` for every regularly supported pair `(φ', f)`
  with `AreKappaMatching b κ σ₀ e₀ μG₀ μH₀ φ' f`, or `Σ(f) = 0` for all such pairs;
- `CyclicInductionGaloisTraceInvarianceStatement`: for an irreducible admissible `τ` of
  `GL_m(E)`, Haar measures `μG`, `μH`, and a Schwartz–Bruhat `f` on `GL_m(E)` supported in the
  elements regular semisimple in `GL_{md}(F)` that `κ`-matches some `φ`, the trace of
  `τ ∘ GL_m(σ₀^j)` at `f` equals the trace of `τ` at `f`, for every `j`;
- `CyclicInductionDiscreteSeriesTraceNonvanishingStatement`: for every Haar measure `μH` on
  `GL_m(E)` there is a Schwartz–Bruhat `f` supported in the elements regular semisimple in
  `GL_{md}(F)`, with `IsKappaTransferCompatible b κ σ₀ e₀ μH f` and `tr τ(f) ≠ 0`;
- `CyclicInductionDiscreteSeriesGlobalComparisonStatement`: the same output as the first
  alternative above, with `tr τ(f)` in place of `Σ(f)` and for every pair of Haar measures.

## Rescaling lemmas

In the section `Scaling`, for a field `F` and the quotient `G_γ \ GL_n(F)` by the centralizer of
`γ`:

- `kappaOrbitalIntegral_smul_measure`: replacing the quotient measure `ν` by `c • ν`, with
  `c : ℝ≥0`, multiplies `kappaOrbitalIntegral κ γ ν φ` by `c`. When `κ ∘ det` is trivial on
  the centralizer this is `integral_smul_nnreal_measure` applied to the weighted orbital
  integral; otherwise both sides are `0`.
- `kappaOrbitalIntegral_const_smul`: replacing `φ` by `a • φ`, with `a : ℂ`, multiplies the
  `κ`-orbital integral by `a`. The weighted orbit function of `a • φ` is `a` times that of `φ`
  (checked on representatives of the quotient), and `integral_const_mul` gives the claim.
- `areKappaMatching_of_smul_measures`: for nonzero `s t : ℝ≥0`, if `φ` and `f` have
  `κ`-matching orbital integrals for the measures `s • μG` and `t • μH`, then `s • φ` and
  `t • f` have `κ`-matching orbital integrals for `μG` and `μH`. Fix `γ` with regular
  semisimple image, centralizer measures `μTH`, `μTG` with the same image in `GL_{md}(F)`, and
  quotient measures `νH`, `νG` compatible with `μH / μTH` and `μG / μTG`. By
  `QuotientIntegration.IsCompatible.smul_ambient` (module
  `Langlands.BaseChange.TraceDistributionHaarScaling`), `t • νH` and `s • νG` are compatible
  with `(t • μH) / μTH` and `(s • μG) / μTG`, so the hypothesis gives
  `Δ(γ) · s · Λ_κ(φ, γ) = t · Λ(f, γ)` for the measures `νG`, `νH`, using the first lemma and
  `TraceFormula.twistedOrbitalIntegral_smul_measure` (module
  `Langlands.BaseChange.RegularTransferMeasures`). The second lemma and
  `twistedOrbitalIntegral_const_smul` (module `Langlands.BaseChange.TraceDistributionHaarScaling`)
  turn the required identity `Δ(γ) · Λ_κ(s • φ, γ) = Λ(t • f, γ)` into the same equation.

## Proof of the implication

Fix the data of `CyclicInductionDiscreteSeriesGlobalComparisonStatement`. Give `GL_{md}(F)` and
`GL_m(E)` the Hausdorff, locally compact, totally disconnected, second countable topologies of
`LocalFieldTopology` and their Borel σ-algebras, as in the statements.

1. `(d : ℂ) ≠ 0`: the basis `b` is indexed by `Fin d`, so `Module.finrank F E = d`, and the
   rank is positive by `Module.finrank_pos`.
2. The Galois-averaged statement applied to the data gives `μG₀`, `μH₀`, the witnesses `hτσ`
   and the two alternatives.
3. Averaging. For all Haar measures `μG`, `μH` and every regularly supported `f` that
   `κ`-matches some `φ'` for `(μG, μH)`, the Galois invariance statement, applied for each
   `j : Fin d` with the witness `hτσ j`, replaces every summand of
   `∑ j, Character.distribution μH (τ ∘ GL_m(σ₀^j)) (hτσ j) f` by
   `Character.distribution μH τ _ f`, so the sum is `d * tr τ(f)`.
4. First alternative. The output is the same `V`, `π`, `hπ`, `A` with the constant `c / d`.
   Let `μG`, `μH` be Haar measures and `(φ', f)` a regularly supported matching pair for them.
   By `exists_eq_smul_of_isHaarMeasure` (module
   `Langlands.BaseChange.TraceDistributionHaarScaling`), `μG = s • μG₀` and `μH = t • μH₀` with
   nonzero `s t : ℝ≥0`. By `areKappaMatching_of_smul_measures`, `s • φ'` and `t • f` match for
   `(μG₀, μH₀)`, and they are still regularly supported. The first alternative and step 3 give
   `d · t · tr_{μH₀} τ(f) = c · s · tr_{μG₀}(π(φ') ∘ A)`, by linearity of the distributions.
   By `distribution_smul_measure` and `twistedDistribution_smul_measure` (same module), the
   required identity `tr_{μH} τ(f) = (c / d) · tr_{μG}(π(φ') ∘ A)` reads
   `t · tr_{μH₀} τ(f) = (c / d) · s · tr_{μG₀}(π(φ') ∘ A)`, which follows after dividing by
   `d ≠ 0`.
5. Second alternative. The nonvanishing statement for `μH₀` gives a regularly supported,
   `κ`-transfer-compatible `f` with `tr τ(f) ≠ 0`. Part (ii) of `cyclicInductionRegularTransfer`
   (module `Langlands.BaseChange.CyclicInductionRegularTransferProof`) for `(μG₀, μH₀)` gives a
   regularly supported `φ'` with `AreKappaMatching b κ σ₀ e₀ μG₀ μH₀ φ' f`. The second
   alternative gives `Σ(f) = 0`, and step 3 gives `Σ(f) = d · tr τ(f)`; since `d ≠ 0`, this
   contradicts `tr τ(f) ≠ 0`. So the second alternative does not occur.

## Relation to the source

In §8.10 (printed p. 177) Henniart–Herb obtain an identity whose side over `L` is a sum, over
the Galois conjugates of a cuspidal representation `T` with `T_{v₀} ≅ τ` (Lemma 8.11), of
products `∏_{v ∈ S} tr T_v^g(f_v)` of traces against the tests at the places of a finite set
`S` containing `v₀`. At the top of printed p. 178 they note that
`tr T_v^g(b_v φ_v) = tr T_v(b_v φ_v)` for `g` in the Galois group, where for `v` outside `S`
the function `b_v φ_v` is the spherical transfer of §8.8, and deduce from (8.10) an equality
of single products over `S`; this uses that the products for the conjugates are all equal,
which at `v₀` is the invariance of traces under Galois conjugation for the matching test
`f_{v₀}` (§4.4, Remark 2). They then isolate the factor at `v₀` using `tr T_v(f_v) ≠ 0` at the
other places of `S` (§8.7). The Galois-averaged statement keeps the sum of the traces at `v₀`
over the conjugates, and steps 3 and 4 replace it by `d · tr τ(f)` with the local invariance
of traces. Henniart–Herb choose the cuspidal
representation over `K` with the help of §8.7; the second alternative of the Galois-averaged
statement allows that no such representation occurs, and step 5 excludes this case with the
test function of §8.12 and Theorem 3.8 (ii), as in their proof of `c ≠ 0`. The rescaling of
Haar measures is the remark that both sides of the identity are proportional to the measures.

## Sources

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`:
Theorem 3.8 (ii) (printed p. 142), §4.4 Remark 2 (printed p. 149), §§8.2–8.13 (printed
pp. 173–179).
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
