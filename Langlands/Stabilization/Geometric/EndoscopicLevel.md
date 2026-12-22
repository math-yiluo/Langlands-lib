# The endoscopic and stable expansions at an enlarged set of places

Source: J. Arthur, *A stable trace formula I. General expansions* (2002), §10,
Proposition 10.3 (p. 137) and Corollary 10.4 (p. 141); §8, (8.4), (8.6), (8.7)
(pp. 108–109); §2, (2.8) (p. 32).

## Setting

Fix a coefficient case `A` (a K-group `G` with central data `Z`, `ζ`, a finite
set of places `V`, a basis `A.D` on `V` and coefficient families `A.C`), the
proper Levi subgroups `L : OrbitalLevis A` containing a fixed minimal Levi
subgroup, the orders `W : L.WeylOrders` of their Weyl groups, and for every
finite set `S ⊇ V` the data `X S h : L.Level S` of the module `InvariantLevel`:
elliptic data on `S` for `G` (`full`) and for each proper Levi subgroup
(`sub i`), the unit `u^V_S` (`unit`) and functions `r i` standing for
`r^G_M(k)`. The ordinary expansion (2.8) at one coordinate is
`OrbitalLevis.Level.FormulaAt`, and `OrbitalLevis.InvariantFormula` asks for it
at every `γ` and every sufficiently large `S`.

## Definitions

For `X : L.Level S`:

* `fullEndoscopicRow γ` is the coefficient (8.6)
  `a^{G,E}_ell(γ, S) = Σ_{k ∈ K^{V,E}_ell(G,S)} a^{G,E}_ell(γ × k) r^G(k)`
  (`Indexed.aEndEllS` at the unit).
* `properEndoscopicRow W γ` is
  `Σ_i |W^{M_i}_0| |W^G_0|⁻¹ Σ_{k ∈ K^{V,E}_ell(M_i,S)} a^{M_i,E}_ell(γ_{M_i} × k) r^G_{M_i}(k)`,
  with the term of one Levi subgroup given by `LeviInduction.endoscopicTerm`
  (module `LeviEllipticTerms`).
* `EndoscopicFormulaAt W γ` is (10.10):
  `a^{G,E}(γ) = fullEndoscopicRow γ + properEndoscopicRow W γ`.
* `fullStableRow h δ`, for quasisplit `G`, is the coefficient (8.7)
  `b^G_ell(δ, S) = Σ_{ℓ ∈ L^{V,E}_ell(G,S)} b^G_ell(δ × ℓ) r^G(ℓ)`
  (`Indexed.bEllS` at the unit).
* `properStableRow W hM s δ` is
  `Σ_i |W^{M_i}_0| |W^G_0|⁻¹ Σ_{ℓ ∈ L^V_ell(M_i,S)} b^{M_i}_ell(δ_{M_i} × ℓ) s^G_{M_i}(ℓ)`
  for `δ ∈ Δ(G,V,ζ)` and `0` otherwise, with the term of one Levi subgroup
  given by `OrbitalLevis.stableTerm`. Here `hM i` says that `M_i` is
  quasisplit and `s i` stands for the function `s^G_{M_i}(ℓ)`.
* `StableFormulaAt W h hM s δ` is (10.11), together with the vanishing of
  `b^G(δ) - b^G_ell(δ,S)` off `Δ(G,V,ζ)`:
  `b^G(δ) = fullStableRow h δ + properStableRow W hM s δ`.

`OrbitalLevis.EndoscopicFormula W X s hM` collects the conclusions of
Proposition 10.3:

* (a) for every `γ ∈ L.ΓE` (Arthur's `Γ^E(G,V,ζ)`), `EndoscopicFormulaAt W γ`
  holds for every sufficiently large `S` (`∀ᶠ S in atTop`, for every proof of
  `V ⊆ S`);
* (b) if `G` is quasisplit, then for every `δ ∈ L.ΔE` (Arthur's
  `Δ^E(G,V,ζ)`), `StableFormulaAt` holds for every sufficiently large `S`.

The threshold for `S` may depend on the element, as in
`OrbitalLevis.InvariantFormula`. The argument `s S h i` gives the function
`s^G_M(ℓ)` of the Levi subgroup `L.levi i` at `S`, and `hM` says that the Levi
subgroups of a quasisplit `G` are quasisplit.

## Statement

`OrbitalComparisonOfEllipticStatement` is the part of Corollary 10.4 ("Global
Theorem 1 implies Global Theorem 1′") about coefficients. Its hypotheses are:

1. `(L.levi i).RestrictionLaws` for every `i`;
2. the ordinary expansion (2.8), `OrbitalLevis.InvariantFormula W X`;
3. the expansions of Proposition 10.3, `L.EndoscopicFormula W X s hM`;
4. for every sufficiently large `S`:
   * the support conditions `CoefficientFamilies.EllipticInputs` on the
     elliptic coefficients on `S` of `G` and of every proper Levi subgroup;
   * Global Theorem 1 on `S` for `G` and for every proper Levi subgroup, in the
     form `CoefficientFamilies.EllipticComparison` (on admissible elements);
   * a product `δ × ℓ` in the stable basis on `S` has `δ` in the stable basis
     `A.D.Δ` on `V`;
5. `S` large relative to each `γ ∈ L.ΓE`: every product `γ × k` in
   `Γ^E_ell(G,S,ζ)` is admissible, and so is every product `μ × k` in
   `Γ^E_ell(M_i,S,ζ)` for `μ` with `(L.levi i).resΓ γ μ ≠ 0`;
6. `S` large relative to each `δ ∈ L.ΔE`: every product `δ × ℓ` in
   `Δ^E_ell(G,S,ζ)` is admissible.

The conclusion is `L.OrbitalComparison`, Global Theorem 1′: `a^{G,E}(γ) = a^G(γ)`
for `γ ∈ L.ΓE`, and, for quasisplit `G`, `b^G(δ) = 0` for `δ ∈ L.ΔE` outside
`L.Δ`.

## Relation to Arthur's argument

Arthur derives Corollary 10.4 from Proposition 10.3, (2.8) and (8.4)–(8.7). The
terms with `M = G` in (2.8) and (10.10) are `a^G_ell(γ, S)` and
`a^{G,E}_ell(γ, S)`, and Global Theorem 1 for `G` on `S` makes them equal. The
term of a proper Levi subgroup `M` involves `a^M_ell(μ × k)` and
`a^{M,E}_ell(μ × k)`, and Global Theorem 1 for `M` on `S` makes them equal. For
`δ` outside `Δ(G,V,ζ)`, (10.11) leaves only `b^G_ell(δ, S)`, and each `δ × ℓ`
lies outside the stable basis on `S`, so Global Theorem 1(b) for `G` on `S`
makes it vanish.

In the abstract framework Global Theorem 1 is stated on admissible elements
only, so the statement asks for admissibility of the products that occur. The
restriction laws give `L.Δ = L.ΔE ∩ A.D.Δ`, which identifies Arthur's
`Δ^E(G,V,ζ) \ Δ(G,V,ζ)` with the elements of `L.ΔE` outside `A.D.Δ`.

Arthur proves Proposition 10.3 and Corollary 10.4 for `V` containing
`V_ram(G,ζ) ∪ V_fund(G)` (Assumption 5.2). The statement here has no such
hypothesis. That condition on `V` is a hypothesis of Proposition 10.3, so it
enters only through `OrbitalLevis.EndoscopicFormula`. The statement is meant to
be applied with `V ⊇ V_ram(G,ζ) ∪ V_fund(G)`.

The module contains definitions and the statement only; it proves nothing.
