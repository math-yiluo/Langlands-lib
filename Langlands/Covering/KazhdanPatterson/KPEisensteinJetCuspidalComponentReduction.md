# Cuspidal components of Kazhdan–Patterson Eisenstein jets, from two inputs

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinJetCuspidalComponentReduction`
states, in the namespace `Langlands.KazhdanPatterson`, the proposition
`KPEisensteinSeriesCuspidalComponentStatement` and

`KPEisensteinJetCuspidalComponentReductionStatement :=
KPCoverFrechetContinuationStatement → KPEisensteinSeriesCuspidalComponentStatement →
KPEisensteinJetCuspidalComponentStatement`

(universes `u`, `w`), and proves the reduction statement: the theorem
`kpEisensteinJetCuspidalComponentReduction` applies `kpEisensteinJetCuspidalComponent_of_inputs`,
which applies the continuation hypothesis to the chosen section and invokes
`kpEisensteinJetCuspidalComponent_of_section_continuation`. The latter theorem uses the
Fréchet continuation of that section with the convergence-chamber vanishing hypothesis.
`KPCoverFrechetContinuationStatement` is stated in
`Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationInputs`. The conclusion
`KPEisensteinJetCuspidalComponentStatement` is stated in
`Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction`.

Notation as in that module: `E = D.cocycle.Extension` is the adelic cover with the topology
`D.adelicTopology`, `p = kpNumberFieldAdelicProjection D : E →* GL_r(𝔸_K)`, `σ` lifts
`GL_r(K)`, a standard block parabolic subgroup is a shape `P : BlockShape r`, the Borel subgroup
is `BlockShape.singletons r`, and `KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P φ` says
that `φ` pairs to zero with every pseudo-Eisenstein series
`θ_χ = genuineEisensteinSeries σ P χ`, for every left Haar measure `μ`, every fundamental domain
`F₀` of `σ(GL_r(K))` and every cuspidal test function `χ` along `P` that satisfies the weighted
finiteness condition on that chosen `F₀` (the product `φ θ_χ` is integrable on `F₀` with integral
zero). Whether a test function is admitted depends on the chosen domain: the matrix height is not
invariant under `σ(GL_r(K))`, as the Markdown of
`Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction` explains.

## The new input: the convergent range

`KPEisensteinSeriesCuspidalComponentStatement`: for the Kazhdan–Patterson data of the target (a
number field `K` with compact adele quotient, `n`, `r`, a finite abelian group `A` of exponent
dividing `n`, a restricted product cocycle datum `D` on the tame level, `c`, local topologies with
the openness and local homeomorphism hypotheses, a lift `σ` of the rational points with
`p (σ γ) = γ`), a character `ε : A →* ℂˣ`, a quasicharacter `ω` of the preimage of the power
centre with `IsKPEisensteinCharacter D c σ ε ω` and real exponent `l`
(`IsKPEisensteinExponent D c ω l`), every `ν : Fin r → ℂ` with
`IsKPEisensteinDominant (fun i => l i + (ν i).re)`, every section
`f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω` (the space `𝓕₀(ω)`), every family `F` with
`IsFlatBorelFamily p f F`, and every shape `P ≠ BlockShape.singletons r`,

`KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P (kpEisensteinSeries D σ (F ν))`.

Here `kpEisensteinSeries D σ (F ν) g = ∑_{γ ∈ B(K)\GL_r(K)} F ν (σ γ g)` is the Borel Eisenstein
series of Kazhdan and Patterson, which converges absolutely in this range of `ν`.

### Relation to the source

The statement is derived: it extends to this setting the Bruhat decomposition calculation of
Mœglin–Waldspurger II.1.7 (pp.91–93), and it is not a transcription of a printed result. The
Proposition of II.1.7 (p.92) assumes a cuspidal datum `(M, π)`, a parameter with
`⟨Re π, α^∨⟩ ≫ 0` for the positive roots `α` (sufficiently positive), and a section `φ_π` in the
`π`-isotypic space `A(U(𝔸)M(k)\G)_π` of automorphic forms. It computes the constant term of
`E(φ_π, π)` along a standard parabolic subgroup `P' = M'U'` as
`∑_{w ∈ W(M,M')} E^{M'}(M(w,π)φ_π, wπ)`. In I.3.4 (p.45) the cuspidal components of an
automorphic form are functionals on the space `C₀` of functions `b(H_P(g)) ψ(g)`, with `b`
smooth and compactly supported in the split coordinate and `ψ` built from cusp forms on `M_P`.

The statement here differs in three ways:

- the parameter `ν` ranges over the whole strict Kazhdan–Patterson convergence chamber
  `IsKPEisensteinDominant (l + Re ν)` (Kazhdan–Patterson §II.1, pp.108–109), not only over
  sufficiently positive parameters;
- the section `f` lies in `kpEisensteinSections`, the smooth finite-level space `𝓕₀(ω)`, and
  need not be `K`-finite;
- the conclusion `KPHasVanishingCuspidalComponent` pairs with `θ_χ` for every continuous cuspidal
  test function `χ` (`IsKPCuspidalTest`) that satisfies the weighted finiteness condition on the
  chosen fundamental domain `F₀`, instead of the space `C₀` of I.3.4. The two classes are not
  compared on an arbitrary `F₀`: a test function of I.3.4 stays fixed when the domain changes,
  while its weighted integral can diverge on a domain made of pieces translated far out by
  rational elements. As the Markdown of
  `Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction` notes, the
  test functions of I.3.4 satisfy the weighted condition on a fundamental domain contained in a
  Siegel set.

The argument below needs neither intertwining operators nor `K`-finiteness. It uses only the left
invariance of `F ν` under the lifted unipotent radical of the Borel subgroup and under `σ(B(K))`,
the cuspidality of `χ` along `M_P`, and one global estimate that makes every exchange of sums and
integrals absolutely convergent.

### Why the statement holds

Write `E_ν = kpEisensteinSeries D σ (F ν)`, `ht g = height (p g)` (the matrix height
`AdelicMatrixHeight.height K r`), `W` for the Weyl group, and `N_B`, `N_P` for the unipotent
radicals of the Borel subgroup `B` and of `P = M_P N_P`.

1. *Global estimate.* The section `f` satisfies the spherical bound
   `|f x| ≤ M · iwasawaWeight (l + ρ) (p x)` (`kpEisensteinSection_exists_norm_le_iwasawaWeight`).
   So `|F ν x| ≤ M · iwasawaWeight (l + Re ν + ρ) (p x)`
   (`HasKPEisensteinSphericalBound.flatBorelFamily`). By `exists_iwasawaWeight_mul_le_height_pow`
   with `h = p g`, and since `p (σ γ g) = γ · p g`,
   `∑_{γ ∈ B(K)\GL_r(K)} |F ν (σ γ g)| ≤ M M' · ht g ^ d · ∑_γ iwasawaWeight (l + Re ν + ρ) γ`.
   The last sum is finite by `adelicBorelWeight_summable`, whose hypothesis is exactly
   `IsKPEisensteinDominant (l + Re ν)`. Hence `∑_γ |F ν (σ γ g)| ≤ C · ht g ^ d` for every `g`.
2. *Integrability.* The weighted finiteness condition with exponent `d` and step 1 give
   `∫_{F₀} (∑_γ |F ν (σ γ g)|) (∑_{δ ∈ P(K)\GL_r(K)} |χ (σ δ g)|) dμ < ∞`. So `E_ν θ_χ` is
   integrable on `F₀`. The same bound dominates every sum and integral below, so each exchange is
   justified by Fubini–Tonelli.
3. *First unfolding.* The translates `σ(δ) F₀`, for `δ` in a set of representatives of
   `P(K)\GL_r(K)`, form a fundamental domain for `σ(P(K))`, and `μ` is left invariant. Since `E_ν`
   is left `σ(GL_r(K))`-invariant, `∫_{F₀} E_ν θ_χ dμ = ∫_{σ(P(K))\E} E_ν χ`.
4. *Bruhat decomposition*, as in the proof of II.1.7: `GL_r(K) = ⊔_w B(K) w P(K)`, where `w` runs
   over the representatives of `W/W_P` of minimal length. So
   `E_ν(g) = ∑_w ∑_{π ∈ P_w(K)\P(K)} F ν (σ(w π) g)` with `P_w = P ∩ w⁻¹ B w`. Unfolding the
   sum over `π` gives `∫_{σ(P(K))\E} E_ν χ = ∑_w ∫_{σ(P_w(K))\E} F ν (σ(w) g) χ(g) dμ`.
5. *Second unfolding.* Since `w` has minimal length, `w` maps the positive roots of `M_P` to
   positive roots, so `P_w = B_M ⋉ (N_P ∩ w⁻¹ B w)` with `B_M = B ∩ M_P`, and the unipotent group
   `V_w = N_{B_M} ⋉ (N_P ∩ w⁻¹ B w)` is normal in `P_w` with `w V_w w⁻¹ ⊆ N_B`. On a central cover
   of `GL_r(𝔸)` the homomorphic section over a unipotent subgroup is unique (Mœglin–Waldspurger,
   Appendix I, p.273, in characteristic `0`). So conjugation by `σ(w)` carries the lift of `V_w(𝔸)`
   into the lift of `N_B(𝔸)`, and `g ↦ F ν (σ(w) g)` is left invariant under the lift of
   `V_w(𝔸)`. Integrating first over the compact quotient `V_w(K)\V_w(𝔸)` of volume one, the
   `w`-term becomes the integral of `F ν (σ(w) g)` against
   `∫_{V_w(K)\V_w(𝔸)} χ(v g) dv = ∫_{N_B(K)\N_B(𝔸)} χ(n g) dn` (`χ` is left invariant under the
   lift of `N_P(𝔸)`). This is the constant term of `χ` along `B`.
6. *Cuspidality.* Since `P` is not the Borel subgroup, some `a` with `0 < a < r` is not a cut of
   `P`. Then `N_B = N_{(a,r-a)} · (N_B ∩ M_{(a,r-a)})`, and the constant term of `χ` along `B`
   is an average of `blockUnipotentAverage (U.lift h) χ`. That function is zero by item 4 of
   `IsKPCuspidalTest`. So every `w`-term vanishes and `∫_{F₀} E_ν θ_χ dμ = 0`.

Appendix I of Mœglin–Waldspurger treats central extensions of `G(𝔸)` by finite groups with a
lift of `G(k)`, which is the situation of the cover `E` with the lift `σ`.

## Results and proofs

- `Langlands.Analysis.Meromorphic.IsLocalNumeratorChart ψ W q Φ S`, for `ψ : V → ℂ` on a complex
  normed space `V`: `W` is a preconnected open set, `q` and `Φ` are holomorphic on `W`, `q` is
  not identically zero on `W`, `S` is open with `W ⊆ closure S`, and `q s * ψ s = Φ s` for
  `s ∈ W ∩ S`. This is the local form `q ψ = Φ` of a meromorphic function, with `S` the set where
  the identity holds.

- `IsLocalNumeratorChart.eqOn_zero`: if every point of `V` lies in the domain of a local numerator
  chart of `ψ`, and `ψ` vanishes on a nonempty open set `O`, then `Φ = 0` on `W` for every local
  numerator chart `(W, q, Φ, S)` of `ψ`. Proof: let `Z` be the set of points `t` such that every
  chart whose domain contains `t` has `Φ = 0` on its domain. Three private lemmas compare two
  charts. If `ψ` vanishes on a nonempty open subset of `W`, then `Φ` vanishes near a point of `S`
  there, hence on `W` by the identity theorem (`eqOn_zero_of_differentiableOn_of_eventuallyEq_zero`).
  If `Φ = 0` on `W`, then on any nonempty open subset of `W` the set `S ∩ {q ≠ 0}` is a nonempty
  open set (`exists_ne_zero_of_differentiableOn`) where `ψ = Φ / q = 0`. So two charts whose
  domains meet vanish together. Hence `Z` is open, its complement is open, and `Z` contains `O`;
  `V` is connected, so `Z = V`.

- `Langlands.Analysis.Meromorphic.integral_iteratedDeriv_mul_eq_zero`: let `h t x` be holomorphic
  in `t` on the closed disc `|t| ≤ ρ` (`ρ > 0`) for every `x`, strongly measurable in `x` for `t`
  on the circle `|t| = ρ`, and let `θ` be strongly measurable with `‖h t x * θ x‖ ≤ b x` on the
  circle for an integrable `b`. If `∫ h t x * θ x ∂μ = 0` for every `t` on the circle, then
  `∫ iteratedDeriv j (fun t => h t x) 0 * θ x ∂μ = 0` for every `j`. Proof: the Cauchy formula
  for derivatives (`DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul`) writes the
  `j`-th derivative as `j!/(2πi)` times an integral over `[0, 2π]` of the circle parametrization.
  The integrand vanishes where `b` does. On the σ-finite set `T` outside which `b` vanishes almost
  everywhere (`AEFinStronglyMeasurable.sigmaFiniteSet`), the integrand is dominated by
  `ρ^{-j} b x`, so Fubini (`intervalIntegral_integral_swap`) exchanges the two integrals, and the
  inner integrals vanish by hypothesis.

- `Langlands.Covering.CentralCover.exists_integralPairingCLM`: for a covering map
  `π : E →* G(𝔸_F)` and an a.e. strongly measurable `θ` on `E` with
  `∫⁻ ‖π e‖^R ‖θ e‖ dμ < ∞` (the weight `growthWeight rho π R`), there is a continuous linear form
  `Λ` on the Fréchet space `UniformGrowthFrechetSpace … R L` with `Λ x = ∫ toFun x e * θ e dμ`.
  Proof: `|toFun x e| ≤ ‖weightedOneCLM x‖ · ‖π e‖^R`, so `e ↦ toFun x e * θ e` is integrable
  and `|Λ x| ≤ ‖weightedOneCLM x‖ · J` with `J` the finite weighted integral. The map
  `weightedOneCLM` is continuous, so `Λ` is continuous at `0`, hence continuous; the Fréchet space
  is a topological additive group because `π` is a covering map
  (`UniformGrowthFrechetSpace.isTopologicalAddGroup`).

- `kpEisensteinModerateJetCuspidalComponent`. Fix a section `f` and its
  continued series `Eis` on the open dense set `U`. It equals `kpEisensteinSeries D σ (F ν)` in
  the dominant range for flat families `F` through `f`. Let `W` be open, with `d` and `G`
  holomorphic on `W` and `d ν * Eis ν g = G ν g` on `W ∩ U`. Assume all line jets
  `lineJet G ν e j` (`ν ∈ W`) are continuous and of moderate growth for the adelic matrix height. This is the hypothesis on the jets in `KPEisensteinModerateJetCuspidalComponentStatement`.
  Fix `ν₀ ∈ W`, a direction `e`, `j`, a shape `P` other than the Borel shape,
  `μ`, `F₀` and a test function `χ` with the weighted finiteness condition, and put
  `θ = genuineEisensteinSeries σ P χ`.
  1. If `r = 0` there is only one block shape (a shape of `0` has no blocks), so `P` is the Borel
     shape, a contradiction. Let `r > 0`.
  2. `θ` is measurable (`Measurable.tsum`; `GL_r(K)` is countable because `K` is), and
     `‖θ g‖ ≤ ∑' c, ‖χ (σ c.out * g)‖`. With the matrix height `ht g = height (p g)` (continuous
     and `≥ 1` for `r > 0`), the finiteness condition makes `C · ht^k · |θ|` integrable on `F₀`
     for all `C`, `k`. So `φ θ` is integrable on `F₀` for every continuous `φ` with
     `|φ| ≤ C · ht^k`.
  3. For the closed matrix embedding of `exists_kpMatrixEmbedding`, the growth weight
     `‖·‖^R` of every Fréchet space of uniform moderate growth is bounded by `C · ht^k`. So, by
     `exists_integralPairingCLM` and step 2, integration against `θ` on `F₀` is a continuous
     linear form `Λ` on each of these spaces.
  4. Put `ψ ν = ∫_{F₀} Eis ν f · θ dμ`. In the dominant range, `Eis ν f` is the Eisenstein series
     of the flat family through `f` (`isFlatBorelFamily_flatBorelFamily`), and the new input gives
     `ψ ν = 0`. The dominant range is open and nonempty (`isOpen_setOf_isKPEisensteinDominant`,
     `nonempty_setOf_isKPEisensteinDominant`).
  5. Every `t : ℂʳ` lies in the domain of a local numerator chart of `ψ`.
     The continuation hypothesis for `f` gives a meromorphic family `F'` with values in a
     Fréchet space, equal to `Eis` on its domain of holomorphy `S`.
     `exists_holomorphicNumerator_of_isMeromorphicOn` gives a connected open `W_t ∋ t`, a scalar
     `q` not identically zero near `t` and `k` with `q • F' = k` on `S ∩ W_t`. Then
     `(W_t, q, Λ ∘ k, image of S)` is a chart, by step 3 and the density of `S` given by the flat
     meromorphy of `F'`. By `IsLocalNumeratorChart.eqOn_zero` and step 4, `Λ (k ν) = 0` for all
     `ν` in the domain of every chart. In particular this holds on the chart `W₀` at `ν₀`.
  6. On `Ω = W ∩ W₀`, `q₀ ν · G ν g = d ν · toF (k₀ ν) g` for every `g`. This holds on the dense
     subset `Ω ∩ U ∩ image(S₀)`, where both sides equal `q₀ ν d ν Eis ν f g`, and both sides are
     continuous on `Ω`.
  7. A bound for `G` uniform near `ν₀`. The functions `ν ↦ d ν · ‖π g‖^{-R₀} toF (k₀ ν) g` are
     holomorphic, bounded on a closed ball around `ν₀` uniformly in `g` (`exists_bound_weightedOne`
     and continuity of `d`), and each is bounded by `M_g |q₀ ν|` near `ν₀` (step 6 and continuity
     of `G · g`). `Langlands.Analysis.exists_uniform_division` divides them by `q₀`. On an open
     `V ∋ ν₀` the quotients `H ν g` are holomorphic and bounded by some `M` for all `g`. By step 6
     and density of `{q₀ ≠ 0}` in `V`, `G ν g = H ν g ‖π g‖^{R₀}`, so
     `|G ν g| ≤ M C_w · ht g^{k_w}` for `ν ∈ V`.
  8. `∫_{F₀} G ν · θ dμ = 0` for `ν ∈ V`. It is continuous in `ν` on `V` by dominated
     convergence with the bound of step 7. Where `q₀ ν ≠ 0`, it equals `d ν Λ₀ (k₀ ν) / q₀ ν = 0`
     by steps 5 and 6. That set is dense in `V`.
  9. Choose `ρ > 0` with the closed disc `ν₀ + t e`, `|t| ≤ ρ`, inside `V`.
     `integral_iteratedDeriv_mul_eq_zero`, with `h t g = G (ν₀ + t e) g`, the bound of step 7 and
     step 8, gives `∫_{F₀} lineJet G ν₀ e j · θ dμ = 0`. The jet is continuous, and its moderate
     growth bounds it by `C · ht^k`. Step 2 makes the product integrable on `F₀`.

- `kpEisensteinJetCuspidalComponent_of_section_continuation` specializes this proof to smooth
  metaplectic jets. Their uniform moderate growth applied to the unit of the enveloping algebra
  gives ordinary moderate growth because the unit acts as the identity
  (`ArchimedeanGL.envelopingAction_one` through `envelopingDerivative_eq_of_slice`).

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
  Tracts in Mathematics 113, 1995, registered as `moeglin-waldspurger-1995-spectral-decomposition`:
  I.3.4 (p.45, cuspidal components as functionals on `C₀`); II.1.7 (pp.91–93, constant terms of
  Eisenstein series by the Bruhat decomposition), whose calculation
  `KPEisensteinSeriesCuspidalComponentStatement` extends; IV.1.9 (p.140) for the continued
  series; Appendix I (pp.273–274, unique lifts of unipotent subgroups into a central extension).
- D. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1,
  pp.108–109, for the sections, the flat families, the Eisenstein series on the cover and its
  strict convergence chamber.

## Provenance

`KPEisensteinSeriesCuspidalComponentStatement` is derived. It extends the Bruhat decomposition
calculation of Mœglin–Waldspurger II.1.7, for the Borel subgroup, to the smooth finite-level
sections of Kazhdan–Patterson on the whole strict convergence chamber, and to the continuous
cuspidal test functions that satisfy the weighted finiteness condition on the chosen fundamental
domain (`KPHasVanishingCuspidalComponent`), in place of the test space `C₀` of I.3.4. The section "Why the
statement holds" gives the argument and the global estimate that justifies it. The reduction is
also derived: it carries the
vanishing from the convergent range to the continued series by the uniqueness of meromorphic
continuation, then to the jets of the regularization by locally uniform bounds and the Cauchy
formula. The locally uniform bounds come from the Fréchet form of the continuation
(`KPCoverFrechetContinuationStatement`), following J. Bernstein and E. Lapid, *On the meromorphic
continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §8.6, registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`.
