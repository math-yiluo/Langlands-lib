# Harish-Chandra's Corollary 6.2 from Theorem 6.1

The module `Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundReduction` carries out
Harish-Chandra's derivation of Corollary 6.2 (Remark 4.5) from Theorem 6.1 for the Lie algebra
`A` of the unit group of a finite-dimensional semisimple algebra over a nonarchimedean local
field of characteristic zero. It states, as
`Langlands.HarmonicAnalysis.LieAlgebraFourierBoundReductionStatement.{u', v'}`, the implication

`RegularOrbitalFourierBoundStatement → LieAlgebraFourierBoundStatement`

(both at the universes `{u', v'}` of `F` and `A`), and proves it:
`Langlands.HarmonicAnalysis.lieAlgebraFourierBoundReduction`. The premise
`RegularOrbitalFourierBoundStatement`
(`Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierBoundStatement`) is
Theorem 6.1 for unit groups: the Fourier transform of a regular orbital distribution is a
locally integrable function `Θ` with `|η|^{1/2} Θ` bounded on compact sets. The conclusion
`LieAlgebraFourierBoundStatement`
(`Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundStatement`) is clauses (1) and (3) of
Theorem 4.4. The module does not prove Theorem 6.1.

The other inputs of Harish-Chandra's proof of Theorem 4.4 enter through their proofs in the
Library: Howe's finiteness theorem `lieAlgebraHoweFiniteness`
(`Langlands.HarmonicAnalysis.UnitConjugation.HoweFinitenessProof`), the density of regular
orbital integrals `lieAlgebraRegularOrbitalDensity` (Theorem 3.1,
`Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityProof`) and the existence of
`G`-domains `lieAlgebraConjugationDomain` (Lemma 4.3,
`Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof`).

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15):

- §4, printed pp. 30–31 (PDF pp. 45–46): Corollary 4.2, Lemma 4.3 and the proof of Theorem 4.4,
  which writes `T̂` on each compact open set `U` as a finite linear combination
  `Σ c_i μ̂_{O_i}` of Fourier transforms of regular orbital integrals.
- Remark 4.5, printed p. 32 (PDF p. 47): "Once Theorem 1.1 is proved completely, it would follow
  from the above proof that the function `|η|^{1/2} T̂` is locally bounded on `g`."
- §6, printed p. 38 (PDF p. 53): Theorem 6.1 ("Let `O` be a regular orbit in `g`. Then the
  function `|η|^{1/2} μ̂_O` is locally bounded on `g`") and Corollary 6.2 ("Let `ω` be a compact
  subset of `g`. Then, for all `T ∈ J(ω)`, the function `|η|^{1/2} T̂` is locally bounded on
  `g`"), with proof "See Remark 4.5".

The implementation follows the proof of Theorem 4.4 together with Remark 4.5. Where the source
works on an arbitrary compact open set, the module partitions `A` into the cosets of one
compact open subgroup, so that the local densities glue without changing them on null sets.

## Helper declarations

In the namespace `Langlands.HarmonicAnalysis.FourierBoundReduction`:

- `WeightedBoundedOnCompacts w Θ`, for `w : A → ℝ` and `Θ : A → ℂ`: for every compact `K`
  there is `C` with `‖Θ Y‖ * w Y ≤ C` for all `Y ∈ K`. With
  `w Y = Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Y))` this is
  clause 3 of `LieAlgebraFourierBoundStatement` and of `RegularOrbitalFourierBoundStatement`.
  `weightedBoundedOnCompacts_zero`, `WeightedBoundedOnCompacts.add` (for a nonnegative weight,
  with the sum of the two constants) and `WeightedBoundedOnCompacts.smul` (with the constant
  multiplied by `‖c‖`).
- `isCompact_coset`, `isClopen_coset`: for an additive subgroup `L₀` of a topological additive
  group, the coset `mk⁻¹ {q}` of `q : A ⧸ L₀` is the translate `a + L₀` of `L₀`
  (`QuotientAddGroup.eq`), so it is compact if `L₀` is compact; it is clopen if `L₀` is open,
  the quotient then being discrete (`QuotientAddGroup.discreteTopology`).
- `support_clopenCutoff_subset`: the support of
  `Langlands.Whittaker.BruhatCompatibleSupport.clopenCutoff hV f` lies in `support f ∩ V`.

## Proof

Let `T ∈ J(ω)` with `ω` compact, and write `w(Y) = |η(Y)|^{1/2}` for the weight above.

1. **Theorem 6.1 for combinations** (`exists_boundedDensity_of_mem_span`). By induction over
   the span (`Submodule.span_induction`), the Fourier transform of every
   `R ∈ span (regularOrbitals F D)` (`FourierRegularityReduction.regularOrbitals`, the orbital
   distributions of regular elements of `D` for all admissible Haar data) is given by a locally
   integrable `Θ` with `WeightedBoundedOnCompacts w Θ`: `RegularOrbitalFourierBoundStatement`
   for the generators, `0` for `0`, and `Θ₁ + Θ₂` and `c • Θ` for sums and scalar multiples.
   The integrals add because `Θ f` is integrable for `Θ` locally integrable and `f` continuous
   with compact support (`LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`), and
   the bounds add because `w ≥ 0`. This is the step of Remark 4.5.

2. **Gluing over cosets** (`exists_boundedDensity_of_cosets`). Let `L₀` be a compact open
   subgroup of a Hausdorff topological additive group `A` with Borel σ-algebra and a measure
   `μ`, and `Φ` a distribution. Suppose each coset `P_q` of `L₀` carries a locally integrable
   `θ_q` with `WeightedBoundedOnCompacts w θ_q` and `Φ f = ∫ θ_q f dμ` for every test function
   `f` supported in `P_q`. Put `Θ(Y) = θ_{[Y]}(Y)`, `[Y]` the coset of `Y`. Then:
   - `Θ` is locally integrable: on the open compact neighbourhood `P_{[x]}` of `x` it equals
     `θ_{[x]}`, which is integrable on the compact set `P_{[x]}`
     (`LocallyIntegrable.integrableOn_isCompact`, `IntegrableOn.congr_fun`).
   - `Φ f = ∫ Θ f dμ` for every test function `f`: the image of the compact support of `f` in
     the discrete quotient is finite (`IsCompact.finite_of_discrete`), and by induction over a
     finite set `s` of cosets covering the support of `g` (`Finset.induction_on`), splitting
     `g = clopenCutoff (P_i) g + clopenCutoff (P_iᶜ) g`, the first part is supported in `P_i`,
     where `Θ = θ_i`, and the second in the cosets of `s` other than `i`; an empty cover forces
     `g = 0`.
   - `WeightedBoundedOnCompacts w Θ`: a compact `K` meets finitely many cosets; with `C_q` the
     constant of `θ_q` for `K`, the sum of `|C_q|` over these cosets bounds `‖Θ Y‖ w(Y)` at
     every `Y ∈ K`.

3. **Corollary 6.2** (`lieAlgebraFourierBoundReduction`). Lemma 4.3
   (`lieAlgebraConjugationDomain`) gives a compact `ω₀` and a clopen conjugation-invariant `D`
   with `ω ⊆ D ⊆ ω₀^G`. The algebra `A` has compact open subgroups containing any compact set
   (`compactOpenExhaustion_of_finiteDimensional`); take one, `L₀`. For a coset `P` of `L₀`,
   which is compact, take a compact open subgroup `M ⊇ P` and let `L` be the annihilator of `M`
   for the self-dual bicharacter `(Y, Z) ↦ ψ(B(Y, Z))`
   (`isSelfDualBicharacter_pairingCharacter`), open because `M` is compact
   (`IsSelfDualBicharacter.isOpen_annihilator`). Corollary 4.2
   (`FourierRegularityReduction.exists_mem_span_regularOrbitals_eq`, from
   `lieAlgebraHoweFiniteness` and `lieAlgebraRegularOrbitalDensity`) gives
   `R ∈ span (regularOrbitals F D)` with `T g = R g` for every `L`-invariant test function `g`.
   For `f` supported in `P ⊆ M`, `f̂` is `L`-invariant
   (`bicharacterFourierSB_annihilatorInvariant`), so with `θ` from step 1 for `R`

   `T̂(f) = T(f̂) = R(f̂) = R̂(f) = ∫ θ f dμ`.

   Step 2, applied to `Φ = T̂` and these `θ`, gives the function `Θ` of
   `LieAlgebraFourierBoundStatement`.

The Borel σ-algebra `borel Aˣ` on the unit group is used to instantiate the inputs that
quantify over one; the conclusion does not involve it.

## Fixed algebra and Fourier inversion

`InvariantFourierBoundForStatement` is the implication for one algebra and
fixed Fourier data. In `invariantFourierBoundFor`, the field is nonarchimedean
local of characteristic zero and the algebra is finite-dimensional and
semisimple with its module topology, with Borel measurable structures on
the algebra and its unit group. Fix a continuous nontrivial unitary
additive character of the field, an invariant symmetric nondegenerate
bilinear pairing and an additive Haar measure. Assume the weighted density
bound for each regular orbital distribution with its compatible measures
and convergent orbital integrals. The conclusion supplies a weighted density
for the Fourier transform of every invariant distribution supported in the
closure of a compact set's conjugation saturation. The proof uses the same
finite-span and coset arguments as above. The universal implication follows
by applying this result at each field and algebra. The fixed-algebra form
allows its premise to be supplied by an induction hypothesis.

`HasWeightedDensity` means representation of a distribution by test
integration against a locally integrable function whose norm times the given
real weight is bounded on each compact set.
`hasWeightedDensity_of_fourier_fourier` applies on a finite-dimensional
module-topological vector space over a nonarchimedean local field, with its
Borel structure. The transform uses a continuous nontrivial unitary additive
character, a symmetric nondegenerate bilinear form and additive Haar measure.
For any even real weight, a weighted density of the double Fourier transform
gives one for the original distribution. Fourier inversion on tests computes
the composed transform as negation of the argument times a nonzero constant.
Reflection preserves additive Haar and compactness, and multiplication by the
reciprocal constant gives the required density.

The fixed-algebra form uses Corollary 6.2 as applied in the induction
of §6.2. The test and distribution transforms follow the conventions in
the introduction. Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups*, AMS, 1999, printed pp. 2 and 38–41.
The double-transform formula follows from
`bicharacterFourier_bicharacterFourier_eq` in
`Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure`.
