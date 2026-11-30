# Schur averaging on the full central quotient

The theorem `Langlands.Representation.compactCentralCoefficientOrbital` proves
`Langlands.Representation.CompactCentralCoefficientOrbitalStatement.{uG, uV}`
for all universes `uG` and `uV`, with every hypothesis of the statement
retained. Let `G` be a topological group with compact quotient
`Q = G ⧸ Subgroup.center G`, let `μ` be a right-invariant probability measure
on the Borel sets of `Q`, and let `ρ` be a smooth irreducible complex
representation on a finite-dimensional space `V`. For `γ ∈ G`, `v ∈ V` and a
smooth functional `ℓ`, the theorem gives a function `c` on `Q` with
\(c(xZ) = \ell(\rho((x^{-1}\gamma x)^{-1})v)\), proves that `c` is
`μ`-integrable, and proves

\[
\int_Q c\,d\mu = \frac{\ell(v)\,\operatorname{tr}\rho(\gamma^{-1})}{\dim_{\mathbf C} V}.
\]

## Source

Deligne, Kazhdan and Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), Introduction §g, printed pp. 36–37: for a group compact
modulo its centre, with the measure of the central quotient normalised to one,
the formal degree is the dimension, and the coefficient integral is given by
formula (a). The Lean proof below is the standard finite-dimensional argument
(averaging, Schur's lemma, trace); it does not follow the cited text line by
line.

## Proof

1. **Descent of conjugation.** The private function `quotientConjugate γ`
   sends the class of `x` to `x⁻¹ * γ * x`. It is well defined: if
   `b = a * z` with `z` central, then `z` commutes with `a⁻¹ * γ * a`, so
   `b⁻¹ * γ * b = a⁻¹ * γ * a`. It is continuous because `G → Q` is a quotient
   map and `x ↦ x⁻¹ * γ * x` is continuous on `G`.

2. **Continuity and integrability.** A basis of `V` transports the norm of
   `Fin (finrank ℂ V) → ℂ` to `V`. For each `v`, the orbit map `g ↦ ρ g v` is
   locally constant by smoothness (`Hecke.orbitMap_locallyConstant`), hence
   continuous. So `f v : q ↦ ρ (quotientConjugate γ⁻¹ q) v` is continuous on
   the compact space `Q`, and therefore integrable for the finite measure `μ`.

3. **The averaged endomorphism.** The Bochner integrals
   \(A v = \int_Q f(v)\,d\mu\) define a complex-linear endomorphism `A` of `V`.
   It commutes with every `ρ h`. A continuous linear map commutes with the
   integral, so `ρ h (A v)` is the integral of `ρ h ∘ f v`. Right invariance
   (`integral_mul_right_eq_self` with the class of `h`) replaces `q` by
   `q * h`. Pointwise, the identity
   `(x⁻¹ * γ⁻¹ * x) * h = h * ((x * h)⁻¹ * γ⁻¹ * (x * h))` then identifies the
   two integrands.

4. **Schur's lemma.** By Mathlib's
   `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`,
   the self-intertwiner `A` is a scalar `s • 1`.

5. **Trace.** The trace of `A` is the finite sum of the diagonal coordinates
   `b.coord i (A (b i))`. Each coordinate is the integral of the corresponding
   coordinate of `f (b i)`, and the finite sum commutes with the integral.
   Cyclicity of the trace (`LinearMap.trace_mul_cycle`) shows that the
   integrand has the constant value `trace (ρ γ⁻¹)` at every point of `Q`.
   Since `μ` has mass one, `trace A = trace (ρ γ⁻¹)`. Irreducibility makes `V`
   nontrivial, so `finrank ℂ V` is positive, and `trace (s • 1) = s * finrank`
   gives `s = (finrank ℂ V)⁻¹ * trace (ρ γ⁻¹)`.

6. **The coefficient.** Take `c q = ℓ (f v q)`. At the class of `x` this is
   `ℓ (ρ (x⁻¹ * γ⁻¹ * x) v)`, and `x⁻¹ * γ⁻¹ * x = (x⁻¹ * γ * x)⁻¹`. The
   functional is continuous on the finite-dimensional space `V`, so `c` is
   continuous and hence integrable. Its integral is `ℓ (A v) = s * ℓ v`, which
   is the stated value.
