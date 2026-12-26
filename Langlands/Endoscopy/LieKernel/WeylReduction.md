# Weyl integration from a decomposition of the Lie algebra measure

The module `Langlands.Endoscopy.LieKernel.WeylReduction` reduces both clauses of
`Langlands.Endoscopy.LieKernel.WeylStatement` (module
`Langlands.Endoscopy.LieKernel.Weyl`) to one identity of measures on the Lie algebra
together with almost-everywhere facts on each Cartan. It does not prove that identity.

## The reduction

Fix a kernel `P` (a unitary additive character, an invariant pairing, a group Haar
measure `P.dg` and centralizer measures `P.measures`) with coherent centralizer
measures, a normalization `N` and a Cartan transversal `C`. For each Cartan
`𝔱ᵢ = Cartan G xᵢ` with torus `Tᵢ = torus G xᵢ`, suppose given

- a measurable weight `ρᵢ : 𝔱ᵢ → ℝ≥0`;
- a measurable orbit map `orbᵢ : 𝔱ᵢ × Tᵢ\G(F) → 𝔤(F)` with
  `orbᵢ (Z, Tᵢ g) = g⁻¹ • Z`;
- that the Weyl order `|W(G(F), Tᵢ)|` is nonzero;
- that for `dZ`-almost every `Z ∈ 𝔱ᵢ` the point `Z` is regular, its torus is `Tᵢ`, and
  `ρᵢ(Z) = b(Z)/a · |D(Z)|`, where `|D(Z)|^{1/2}` is `lieDiscriminantFactor F Z`;
- the decomposition of the self-dual measure

  $$
  dX=\sum_i \frac1{|W(G(F),T_i)|}\,
  (\mathrm{orb}_i)_*\bigl((\rho_i\,dZ_i)\otimes \nu_i\bigr),
  $$

  where `νᵢ` is the quotient measure on `Tᵢ\G(F)` of the centralizer measures at `xᵢ`.

Then `weylSum_of_eq_sum_map` proves the extended clause of `WeylStatement`: for every
Schwartz–Bruhat function `f` and every conjugation-invariant `h` with `f h` integrable
for `dX`, each function `Z ↦ (b(Z)/a) |D(Z)|^{1/2} J(Z, f) h(Z)` is integrable on its
Cartan and the sum over `i` of `|W(G(F),Tᵢ)|⁻¹` times their integrals is
`∫ f h dX`. The theorem `weylSum_one_of_eq_sum_map` derives the ordinary clause by
taking `h = 1`; `f` itself is integrable because it is continuous with compact support
and `dX` is finite on compact sets.

## Proof

1. `integral_eq_sum_of_eq_sum_map` is the abstract computation. If a measure `dx` is
   a finite sum `∑ cᵢ (pᵢ)_*((ρᵢ mᵢ) ⊗ νᵢ)` with `cᵢ > 0` and s-finite factors, an
   integrable `Φ` is integrable for each summand, hence `Φ ∘ pᵢ` is integrable for the
   product measure. Fubini (`integral_prod`, `Integrable.integral_prod_left`) and the
   density formulas for `withDensity` give that `z ↦ ρᵢ(z) ∫ Φ(pᵢ(z, y)) dνᵢ(y)` is
   `mᵢ`-integrable and that `∫ Φ dx` is the weighted sum of the iterated integrals.
2. `sFinite_selfDualMeasure` and `isFiniteMeasureOnCompacts_selfDualMeasure`: the
   self-dual measure of a finite-dimensional space with its module topology is either
   an additive Haar measure or zero, so it is s-finite and finite on compact sets.
   `sFinite_measures_ν`: a quotient measure of the centralizer measures is a regular
   measure on a second-countable locally compact space, hence s-finite.
3. `integral_descend_congr_of_eq`: two orbit measures on equal closed subgroups whose
   subgroup measures have the same image in the ambient group have equal subgroup
   measures, and then equal quotient measures by uniqueness of the compatible
   quotient measure (`TraceFormula.IsCompatible.eq_of_integral_quotientAverageReal`).
   So they integrate descended functions identically.
4. `smul_eq_of_torus_eq` and `orbitalIntegral_eq_of_torus_eq`: if the torus of a
   regular `Z` equals `Tᵢ`, then `Tᵢ` fixes `Z`, and by coherence of the centralizer
   measures (applied with the identity element) the orbital integral of `f` at `Z` is
   the integral over `Tᵢ\G(F)` of `Tᵢ g ↦ f(g⁻¹ • Z)` for `νᵢ`.
5. `weylSum_of_eq_sum_map`. Apply step 1 to `Φ = f h` and the decomposition. For
   almost every `Z ∈ 𝔱ᵢ`, invariance of `h` gives
   `∫ f(orbᵢ(Z, y)) h(orbᵢ(Z, y)) dνᵢ(y) = h(Z) ∫ f(g⁻¹ • Z) dνᵢ`, and by step 4 the
   last integral is the orbital integral of `f` at `Z`. Since `J(Z, f)` is
   `|D(Z)|^{1/2}` times that orbital integral, multiplying by
   `ρᵢ(Z) = (b(Z)/a) |D(Z)|^{1/2} |D(Z)|^{1/2}` gives the integrand
   `(b(Z)/a) |D(Z)|^{1/2} J(Z, f) h(Z)` of the Weyl sum almost everywhere, which
   transfers both integrability and the integral.

J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques*,
J. reine angew. Math. 465 (1995), I.6, pp. 45–46, fixes on `𝔤` and on its subgroups the
Haar measures that the exponential preserves locally and states the Weyl integration
formula (2), `∫_𝔤 f = Σ_T |W(G, T)|⁻¹ ∫_𝔱 |D(X)| ∫_{G/A_T} f(Ad(x) X) dx dX`, in these
exponential measures. The argument above, which writes the Lie algebra measure as a sum
over Cartans of push-forwards along the orbit maps and then applies Fubini, is this
module's; it is not taken from that source.
