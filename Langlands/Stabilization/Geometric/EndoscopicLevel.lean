import Langlands.Stabilization.Geometric.InvariantLevel
import Langlands.Stabilization.Geometric.LeviEllipticTerms

/-!
# The endoscopic and stable coefficient expansions at an enlarged set of places

J. Arthur, *A stable trace formula I. General expansions* (2002), §10, pp. 137–141. For a large
finite set `S ⊇ V`, Proposition 10.3 expands the coefficients `a^{G,E}(γ)` and, for quasisplit `G`,
`b^G(δ)` as

`a^{G,E}(γ) = a^{G,E}_ell(γ, S) + Σ_{M ∈ 𝓛^0} |W^M_0| |W^G_0|⁻¹ Σ_{k ∈ K^{V,E}_ell(M,S)}
  a^{M,E}_ell(γ_M × k) r^G_M(k)`                                                        (10.10)

`b^G(δ) = b^G_ell(δ, S) + Σ_{M ∈ 𝓛^0} |W^M_0| |W^G_0|⁻¹ Σ_{ℓ ∈ L^V_ell(M,S)}
  b^M_ell(δ_M × ℓ) s^G_M(ℓ)`                                                            (10.11)

where the second sum is present only for `δ ∈ Δ(G,V,ζ)`. These are the analogues of the ordinary
expansion (2.8), recorded in `OrbitalLevis.InvariantFormula`. The term with `M = G` is the
coefficient (8.6), respectively (8.7), and the term of a proper Levi subgroup is
`LeviInduction.endoscopicTerm`, respectively `OrbitalLevis.stableTerm`.

`OrbitalLevis.EndoscopicFormula` states (10.10) and (10.11) for every element of the extended
domains and every sufficiently large `S`. `OrbitalComparisonOfEllipticStatement` is the
coefficient part of Corollary 10.4: these expansions, the ordinary expansion (2.8) and Global
Theorem 1 on `S` for `G` and its proper Levi subgroups give Global Theorem 1′.
-/

noncomputable section

open Langlands.Global Filter

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

namespace OrbitalLevis

variable {L : OrbitalLevis A}

namespace Level

variable (X : L.Level S)

/-- The term with `M = G` in (10.10): the coefficient (8.6)
`a^{G,E}_ell(γ, S) = Σ_{k ∈ K^{V,E}_ell(G,S)} a^{G,E}_ell(γ × k) r^G(k)`. -/
def fullEndoscopicRow (γ : A.D.Γ) : ℂ :=
  X.full.I.aEndEllS X.full.C X.unit γ

/-- The proper Levi part of (10.10) with the Weyl multiplicities. -/
def properEndoscopicRow (W : L.WeylOrders) (γ : A.D.Γ) : ℂ :=
  ∑ᶠ i, W.ratio i * (L.levi i).endoscopicTerm (X.sub i).I (X.sub i).C (X.r i) γ

/-- The expansion (10.10) at one coordinate. -/
def EndoscopicFormulaAt (W : L.WeylOrders) (γ : A.D.Γ) : Prop :=
  A.C.aEnd γ = X.fullEndoscopicRow γ + X.properEndoscopicRow W γ

/-- The term with `M = G` in (10.11), for quasisplit `G`: the coefficient (8.7)
`b^G_ell(δ, S) = Σ_{ℓ ∈ L^{V,E}_ell(G,S)} b^G_ell(δ × ℓ) r^G(ℓ)`. -/
def fullStableRow (h : A.G.toMultipleGroup.IsQuasiSplit) (δ : A.D.ΔE) : ℂ :=
  X.full.I.bEllS X.full.C h X.unit δ

/-- The proper Levi part of (10.11) with the Weyl multiplicities, for quasisplit Levi subgroups
and functions `s i` standing for `s^G_M(ℓ)`. -/
def properStableRow (W : L.WeylOrders)
    (hM : ∀ i, (L.levi i).M.G.toMultipleGroup.IsQuasiSplit)
    (s : ∀ i, (X.sub i).I.Stable → ℂ) (δ : A.D.ΔE) : ℂ :=
  ∑ᶠ i, W.ratio i * L.stableTerm i (X.sub i).I (X.sub i).C (hM i) (s i) δ

/-- The expansion (10.11) at one coordinate, for quasisplit `G`. -/
def StableFormulaAt (W : L.WeylOrders) (h : A.G.toMultipleGroup.IsQuasiSplit)
    (hM : ∀ i, (L.levi i).M.G.toMultipleGroup.IsQuasiSplit)
    (s : ∀ i, (X.sub i).I.Stable → ℂ) (δ : A.D.ΔE) : Prop :=
  A.C.b h δ = X.fullStableRow h δ + X.properStableRow W hM s δ

end Level

/-- The conclusions of Proposition 10.3 (STF I, p. 137): (10.10) for every `γ` in
`Γ^E(G,V,ζ) = L.ΓE` and, for quasisplit `G`, (10.11) for every `δ` in `Δ^E(G,V,ζ) = L.ΔE`, each at
every sufficiently large `S`, the threshold depending on the element. Here `s S h i` stands for
the function `s^G_M(ℓ)` of the Levi subgroup `L.levi i` at `S`, and `hM` gives the quasisplit
Levi subgroups of a quasisplit `G`. -/
def EndoscopicFormula (W : L.WeylOrders) (X : ∀ S, A.V ⊆ S → L.Level S)
    (s : ∀ S (h : A.V ⊆ S) i, ((X S h).sub i).I.Stable → ℂ)
    (hM : A.G.toMultipleGroup.IsQuasiSplit →
      ∀ i, (L.levi i).M.G.toMultipleGroup.IsQuasiSplit) : Prop :=
  (∀ γ ∈ L.ΓE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S, (X S h).EndoscopicFormulaAt W γ) ∧
  ∀ hG : A.G.toMultipleGroup.IsQuasiSplit, ∀ δ ∈ L.ΔE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
    (X S h).StableFormulaAt W hG (hM hG) (s S h) δ

end OrbitalLevis

/-- The coefficient part of Corollary 10.4 of STF I (p. 141): Global Theorem 1 implies Global
Theorem 1′. Let `L` be the proper Levi subgroups containing a minimal Levi subgroup, with the
orders `W` of their Weyl groups and the data `X S h` at every finite set `S ⊇ V`. Assume
* the restriction laws of each induction from a proper Levi subgroup;
* the ordinary expansion (2.8) (`OrbitalLevis.InvariantFormula`);
* the expansions (10.10) and (10.11) of Proposition 10.3 (`OrbitalLevis.EndoscopicFormula`);
* for all sufficiently large `S`: the support conditions `CoefficientFamilies.EllipticInputs`
  on the elliptic coefficients on `S` of `G` and of every proper Levi subgroup, Global
  Theorem 1 on `S` for `G` and for every proper Levi subgroup
  (`CoefficientFamilies.EllipticComparison`), and the condition that a product `δ × ℓ` in the
  stable basis on `S` has `δ` in the stable basis on `V`;
* `S` is large relative to each element: for `γ` in `L.ΓE`, every product `γ × k` in
  `Γ^E_ell(G,S,ζ)` and every product `μ × k` in `Γ^E_ell(M,S,ζ)` with `μ` occurring in the
  restriction `γ_M` is admissible, and for `δ` in `L.ΔE`, every product `δ × ℓ` in
  `Δ^E_ell(G,S,ζ)` is admissible.

Then `a^{G,E}(γ) = a^G(γ)` on `Γ^E(G,V,ζ)` and, for quasisplit `G`, `b^G(δ) = 0` on the
complement of `Δ(G,V,ζ)` in `Δ^E(G,V,ζ)` (`OrbitalLevis.OrbitalComparison`).

Arthur proves Proposition 10.3 and Corollary 10.4 for `V ⊇ V_ram(G,ζ) ∪ V_fund(G)`. The
statement has no such hypothesis: that condition on `V` enters only through the hypothesis
`OrbitalLevis.EndoscopicFormula`, and the statement is meant to be applied with such a `V`. -/
def OrbitalComparisonOfEllipticStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} (L : OrbitalLevis A) (W : L.WeylOrders)
    (X : ∀ S, A.V ⊆ S → L.Level S)
    (s : ∀ S (h : A.V ⊆ S) i, ((X S h).sub i).I.Stable → ℂ)
    (hM : A.G.toMultipleGroup.IsQuasiSplit →
      ∀ i, (L.levi i).M.G.toMultipleGroup.IsQuasiSplit),
    (∀ i, (L.levi i).RestrictionLaws) →
    OrbitalLevis.InvariantFormula W X →
    L.EndoscopicFormula W X s hM →
    (∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (X S h).full.C.EllipticInputs ∧ (X S h).full.C.EllipticComparison ∧
      (∀ i, ((X S h).sub i).C.EllipticInputs ∧ ((X S h).sub i).C.EllipticComparison) ∧
      ∀ d l, (X S h).full.I.productE d l ∈ (X S h).full.D.Δ → d ∈ A.D.Δ) →
    (∀ γ ∈ L.ΓE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (∀ k, (X S h).full.I.product γ k ∈ (X S h).full.C.ΓEell →
        (X S h).full.D.admissibleΓ ((X S h).full.I.product γ k)) ∧
      ∀ i μ, (L.levi i).resΓ γ μ ≠ 0 → ∀ k,
        ((X S h).sub i).I.product μ k ∈ ((X S h).sub i).C.ΓEell →
        ((X S h).sub i).D.admissibleΓ (((X S h).sub i).I.product μ k)) →
    (∀ δ ∈ L.ΔE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S, ∀ l,
      (X S h).full.I.productE δ l ∈ (X S h).full.C.ΔEell →
      (X S h).full.D.admissibleΔE ((X S h).full.I.productE δ l)) →
    L.OrbitalComparison

end Langlands.Stabilization.Geometric
