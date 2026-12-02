# Constant terms of the Bruhat summands along a smaller parabolic (proof)

Module `Langlands.Global.AdelicBruhatSummandConstantTermFibreProof`. The theorem
`Langlands.Global.bruhatSummandConstantTermFibre : BruhatSummandConstantTermFibreStatement.{u}`
proves the proposition of the module
`Langlands.Global.AdelicBruhatSummandConstantTermFibreStatement`, with the universe `u` free and
no added hypotheses.

## The result

Let `R ⊆ Q` be standard parabolics. In Lapid (2011, §6, p.322), the constant term along `R` of the summand
`E^Q_{Q_w}(·, M(w, λ)φ_{P_w}, wλ)` of the constant term of `E_P(φ, λ)` along `Q` is the sum of
the summands `E^R_{R_s}(·, M(s, λ)φ_{P_s}, sλ)` over the `s ∈ _RΩ_P` that map to `w` under
`R \ G / P → Q \ G / P`.

For the standard Bruhat data `bQ`, `bR` of `(P, Q)` and `(P, R)`, the theorem gives a threshold
`R₀` with two conclusions for every `R₀`-regular parameter `λ` of `P` and every `w : bQ.Index`.

1. `fam.HasIntegrableConstantTerm R (bQ.summand hKmin w φ λ)`, and
2. `fam.constantTerm R (bQ.summand hKmin w φ λ) = ∑ bR.summand hKmin s φ λ`, the sum over the
   `s : bR.Index` in the Weyl double coset `W_Q w W_P`.

## Proof

1. **Convergence.** `K` has the Iwasawa property for `P`, since `P` contains the minimal
   standard parabolic (`isIwasawaCompact_of_le`). `exists_complexParameterEquiv` gives linear
   coordinates on `X^*(P) ⊗ ℂ`. With these, `eisensteinAbsoluteConvergence` (module
   `Langlands.Global.AdelicEisensteinConvergenceProof`) gives a radius `R₀`, which depends on
   `φ` and the other data. On the regular region of radius `R₀`, the terms of the Eisenstein
   series of `φ` are bounded on compact sets, uniformly on compact sets of parameters, by
   summable sequences. The proof takes this `R₀`. For an `R₀`-regular `λ` it applies the bound
   to the compact set `{λ}`. This gives locally uniform absolute convergence of `E(φ, λ)`.
2. **The partial series.** Let `n_w = bQ.lift w` and `D = Q(F) n_w P(F) ⊆ G(𝔸)`. Let
   `E_w = cellSeries (fam.p I) D φ_λ` (module
   `Langlands.Global.EisensteinConstantTerm.CellSeries`). It is the sum of `φ_λ(γ g)` over the
   cosets `P(F) γ` with `γ⁻¹ ∈ D`.
3. **Cells along `Q`.** For `w' : bQ.Index`, `x ∈ Q(F)` and `y ∈ P(F)`, membership
   `x n_{w'} y ∈ D` is equivalent to `w' = w`. Each point of `G(F)` lies in the double coset
   `Q(F) n_{w''} P(F)` of exactly one index `w''` (`bQ.isDoubleCosetRepresentatives`).
4. **Cells along `R`.** For `s : bR.Index`, `x ∈ R(F)` and `y ∈ P(F)`, membership
   `x n_s y ∈ D` is equivalent to `s ∈ W_Q w W_P`, with `n_s = bR.lift s`. Since `R ≤ Q`, we have
   `R(F) ⊆ Q(F)` (`le_iff_range_le`, `rationalImage_le_of_range_le`). So `x n_s y ∈ D` exactly
   when `n_s ∈ Q(F) n_w P(F)`. By `exists_rationalImage_mul_iff_mem_doubleCoset` (module
   `Langlands.Global.AdelicBruhatCellConstantTerm`), applied with the Coxeter system
   `bQ.system`, this holds exactly when the Weyl element of `n_s` lies in `W_Q w W_P`. That Weyl
   element is `s` (`bR.lift_spec`), and the Weyl element of `n_w` is `w` (`bQ.lift_spec`).
5. **The two constant terms.** `StandardBruhatConstantTermData.constantTerm_cellSeries`
   (module `Langlands.Global.AdelicBruhatCellConstantTerm`) is applied twice. For `bQ` with
   `S = {w}`, step 3 gives `fam.constantTerm Q E_w = bQ.summand hKmin w φ λ`. For `bR` with `S`
   the fibre, step 4 gives `fam.constantTerm R E_w = ∑_{s ∈ W_Q w W_P} bR.summand hKmin s φ λ`.
6. **Regularity of `E_w`.** `E_w` is continuous (`continuous_cellSeries`, with the bound of
   step 1). It is left invariant under `Q(F)` (`cellSeries_mul_left`, with step 3), hence under
   `R(F) ⊆ Q(F)`.
7. **Integrability.** `inducingConstantTermCovariance` (module
   `Langlands.Global.AdelicInducingConstantTermCovariance`) for `Q` shows that
   `fam.constantTerm Q E_w` is continuous and left invariant under `Q(F)`. In particular it is
   left invariant under the rational points of `U_R`, which lie in `R(F) ⊆ Q(F)`. So
   `integrable_subgroupConstantTermIntegrand` (module
   `Langlands.Global.AdelicParabolicConstantTermAutomorphy`) gives integrability of the `U_R`
   constant-term integrand of `fam.constantTerm Q E_w` at every point. Step 5 identifies
   `fam.constantTerm Q E_w` with `bQ.summand hKmin w φ λ`.
8. **Transitivity.** `E_w` is continuous and left `R(F)`-invariant. So
   `fam.constantTerm_constantTerm_of_le_of_rationalParabolicInvariant` (module
   `Langlands.Global.AdelicParabolicCuspidalVanishingReduction`) gives
   `fam.constantTerm R (fam.constantTerm Q E_w) = fam.constantTerm R E_w`. Rewriting both sides
   with step 5 gives the fibre formula.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), pp.309–331
  (`lapid-2011-asymptotic-inner-product-truncated-eisenstein`), §6, p.322 (PDF page 331 of the
  volume).
- The constant-term computation over one double coset is that of Bernstein–Lapid Lemma 6.10 and
  (6.17) (`bernstein-lapid-2024-meromorphic-continuation-eisenstein`) and Mœglin–Waldspurger
  II.1.7 (`moeglin-waldspurger-1995-spectral-decomposition`), restricted to the cells of one
  double coset.

