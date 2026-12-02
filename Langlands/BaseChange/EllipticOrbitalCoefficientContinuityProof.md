# Proof of `EllipticOrbitalCoefficientContinuityStatement`

Lean module: `Langlands.BaseChange.EllipticOrbitalCoefficientContinuityProof`. The module proves

`theorem ellipticOrbitalCoefficientContinuity :
    EllipticOrbitalCoefficientContinuityStatement.{u, uV}`

the proposition of `Langlands.BaseChange.EllipticOrbitalCoefficientContinuityStatement`, with
independent universes `u` of the field and `uV` of the representation space: for a
characteristic-zero nonarchimedean local field `F`, `0 < n`, a Haar measure `μ` on
`GL_n(F) ⧸ Z`, an irreducible representation `π` of `GL_n(F)` with `IsSquareIntegrable π`, a
regular elliptic `γ`, a vector `v` and a smooth functional `ℓ`, the orbital functions
`gZ ↦ ℓ(π(g x g⁻¹) v)` are `μ`-integrable with uniformly bounded `L¹` norm for `x` in an open
neighbourhood of `γ`, and their integral is continuous in `x` at `γ`.

Clozel's proof of Proposition 5 (ii) uses the convergence and local regularity of the orbital
integrals of a coefficient near an elliptic regular element (Laurent Clozel, *Invariant harmonic
analysis on the Schwartz space of a reductive p-adic group*, Progr. Math. 101 (1991), §3,
printed pp. 109–110; literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`). Clozel derives them from the arguments of Howe and of
Harish-Chandra mentioned after Lemma 1 (§2, proof of Theorem 2, printed p. 104). By these
arguments the orbital integral of the coefficient at an elliptic regular `h` converges
absolutely. It also behaves as the orbital integral of a compactly supported function, so it
is locally constant in `h`. He adds that the original argument of Harish-Chandra may also be
replaced by the use of the Howe conjecture as in §2 (Theorem 2 and Propositions 1 and 2,
printed pp. 103–105). The proposition proved here asks only for a uniform local `L¹` bound
and for continuity at `γ`, not for local constancy.

## Proof

The theorem is a composition of results of the Library; it contains no new argument.

1. **Reduction to two inputs.** `ellipticOrbitalCoefficientContinuityReduction` (module
   `Langlands.BaseChange.EllipticOrbitalCoefficientContinuityReduction`) proves that
   `SquareIntegrableCoefficientRapidDecayStatement.{u, uV}` and
   `EllipticSchwartzOrbitalContinuityStatement.{u}` together imply the target: the coefficient
   cut off to the determinant shell of `γ` is a Harish-Chandra Schwartz function, and on that
   shell its orbital functions agree with those of the coefficient.
2. **Rapid decay of the coefficients.** `squareIntegrableCoefficientRapidDecay` (module
   `Langlands.BaseChange.SquareIntegrableCoefficientRapidDecayProof`) proves
   `SquareIntegrableCoefficientRapidDecayStatement.{u, uV}`, Waldspurger's Corollary III.1.2
   for `GL_n` with the minor weight `minorSphericalWeight` in place of `Ξ`.
3. **Orbital integrals of Schwartz functions.** `EllipticSchwartzOrbitalContinuityStatement.{u}`
   is obtained in two steps. Write `Φ = Ξ (1 + σ)^(-r)` for the majorant, with
   `Ξ = minorSphericalWeight F n` and `σ = matrixHeight F n`.
   - `ellipticSchwartzOrbitalUniformBoundReduction` (module
     `Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundReduction`) derives
     `EllipticSchwartzOrbitalUniformBoundStatement.{u}`. That statement says that for some `r`
     the integrals over `GL_n(F) ⧸ Z` of `gZ ↦ Φ(g x g⁻¹)` are at most one finite constant for
     `x` in an open neighbourhood of `γ`. The reduction uses two theorems:
     - `ellipticHeckeOrbitalLocalConstancy` (module
       `Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyProof`). For each fixed compact
       open subgroup `K` there is one open neighbourhood of `γ` on which the orbital integrals
       of all compactly supported `K`-bi-invariant functions equal their values at `γ`
       (Silberger 1979, Corollary 4.8.3; Clozel 1991, §2, Proposition 1).
     - `ellipticSchwartzOrbitalNearbyFiniteness` (module
       `Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessProof`). There is an `r`
       such that every neighbourhood of `γ` contains a point where the orbital integral of `Φ`
       is finite (Silberger 1979, §4.7).

     The reduction takes for `K` a compact open subgroup of integral matrices; `Φ` is
     bi-invariant under it. It applies the first theorem to the height cut-offs `Φ_R`, equal to
     `Φ` where `σ ≤ R` and to `0` elsewhere, which are compactly supported and
     `K`-bi-invariant. On the resulting neighbourhood, intersected with the open set of regular
     elliptic elements, the orbital integrals of every `Φ_R` agree with their values at `γ`.
     Monotone convergence as `R` grows gives the same for `Φ`. The common value is finite
     because it is finite at the point given by the second theorem.
   - `ellipticSchwartzOrbitalContinuityReduction` (module
     `Langlands.BaseChange.EllipticSchwartzOrbitalContinuityReduction`) derives
     `EllipticSchwartzOrbitalContinuityStatement.{u}` from that uniform bound.

All results are applied at the universes `u` and `uV` of the target.
