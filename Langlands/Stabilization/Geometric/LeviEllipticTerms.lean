import Langlands.Stabilization.Geometric.OrbitalDomains
import Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients

/-!
# The terms of a proper Levi subgroup in the expansions (10.10) and (10.11)

J. Arthur, *A stable trace formula I. General expansions* (2002), §10, pp. 137–141. For a proper
Levi subgroup `M` and a large finite set `S ⊇ V`, the term of `M` in (10.10) is
`Σ_{k ∈ K^{V,E}_ell(M,S)} a^{M,E}_ell(γ_M k) r^G_M(k)`, and the term of `M` in (10.11) is
`Σ_{ℓ ∈ L^V_ell(M,S)} b^M_ell(δ_M ℓ) s^G_M(ℓ)` for `δ` in `Δ(G,V,ζ)`, and `0` otherwise. The
restrictions `γ_M`, `δ_M` are given by the matrices `LeviInduction.resΓ` and `LeviInduction.resΔ`.

The data of `M` on `V` and on `S` are a basis `DV` on `V`, a basis `DS` on `S` with coefficient
families `C` (so that `C.aEndEll` is (7.3) for `M` on `S`), products `J : P.Indexed`, and the
functions `r^G_M(k)` and `s^G_M(ℓ)`.

`LeviEndoscopicRegroupingStatement` is the last step of the calculation of (10.13) on
pp. 140–141, for one Levi subgroup `M`.
-/

noncomputable section

open Langlands.Global

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)]
    {V S : Finset (Place F)} {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (J : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)

/-- The function `r^G_M(ℓ) = Σ_k Δ(ℓ, k) r^G_M(k)` of (8.1) on `L^E(M^V_S)`, for a function
`rM` standing for `r^G_M(k)` on `K(M^V_S)` (STF I, p. 105). -/
def leviTransferred (rM : Z.unramifiedClasses V S → ℂ) (l : J.Stable) : ℂ :=
  (J.transferRow l).sum fun k a => a * rM k

/-- The coefficient `Σ_{k ∈ K^{V,E}_ell(M,S)} a^{M,E}_ell(γk) r^G_M(k)` of an element `γ` of the
basis for `M` on `V` (STF I, p. 137, (10.10)). -/
def leviEndoscopicCoefficient (rM : Z.unramifiedClasses V S → ℂ) (e : DV.Γ) : ℂ :=
  ∑ᶠ k ∈ J.endoscopicEllipticClasses C, C.aEndEll (J.product e k) * rM k

/-- The coefficient `Σ_{ℓ ∈ L^V_ell(M,S)} b^M_ell(δℓ) s^G_M(ℓ)` of an element `δ` of the extended
endoscopic basis for quasisplit `M` on `V`, for a function `sM` standing for `s^G_M(ℓ)`
(STF I, p. 137, (10.11)). -/
def leviStableCoefficient (h : G.toMultipleGroup.IsQuasiSplit) (sM : J.Stable → ℂ)
    (d : DV.ΔE) : ℂ :=
  ∑ᶠ l ∈ J.stableEllipticClasses C, C.bEll h (J.productE d l) * sM l

/-- The value `r^G_M(δ_S, f) = r^G_M(ℓ) g^E(δ)` at an element `δ_S = δℓ` of the extended
endoscopic basis for `M` on `S`, where `g` is a test on `M` on `V` (in (10.13), `g = f_M`). It is
`0` at an element that is not a product (STF I, p. 140). -/
def leviEndoscopicValue (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space) (d : DS.ΔE) : ℂ :=
  ∑ᶠ y ∈ {y : DV.ΔE × J.Stable | J.productE y.1 y.2 = d},
    J.leviTransferred rM y.2 * DV.endoscopic y.1 g

open Classical in
/-- The sum over `M' ∈ 𝓔_ell(M,V)` in (10.13) for one Levi subgroup `M` (STF I, p. 140):
`Σ_{M'} ι(M,M') Σ_{δ'_S} b^{M̃'}_ell(δ'_S) r^G_M(δ'_S, f)`.

The data `M'` other than `M` are the representatives of `C.proper`, and `unram` marks those in
`𝓔_ell(M,V)`. The coefficient of the pair `x = (M', δ'_S)` is `ι(M,M') b^{M̃'}_ell(δ'_S)`, and
`r^G_M(δ'_S, f)` is `leviEndoscopicValue` at the image of `δ'_S`, or `0` for an irrelevant pair.
For quasisplit `M` the datum `M' = M` contributes `Σ_{δ_S} b^M_ell(δ_S) r^G_M(δ_S, f)` over the
stable basis for `M` on `S`. -/
def leviDatumSum (unram : C.proper.reps.Index → Prop) (rM : Z.unramifiedClasses V S → ℂ)
    (g : TV.space) : ℂ :=
  (∑ᶠ x ∈ {x : C.proper.Pair | unram x.1},
      ((C.proper.aux x.1).weight : ℂ) * C.lower .elliptic x *
        ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g)) +
    if h : G.toMultipleGroup.IsQuasiSplit then
      ∑ᶠ d ∈ DS.Δ, C.bEll h d * J.leviEndoscopicValue rM g d
    else 0

end GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    [DecidableEq (Place F)]

/-- The term of a proper Levi subgroup `M` in (10.10), without the factor `|W^M_0| |W^G_0|⁻¹`:
`Σ_{k ∈ K^{V,E}_ell(M,S)} a^{M,E}_ell(γ_M k) r^G_M(k) = Σ_μ res(γ, μ) Σ_k a^{M,E}_ell(μk) r^G_M(k)`,
with the restriction matrix `I.resΓ` (STF I, p. 137, and §2, p. 32). -/
def LeviInduction.endoscopicTerm (I : LeviInduction A) {S : Finset (Place F)}
    {TS : GeometricTests I.M.ζ S} {DS : DistributionBasis I.M.ζ S TS}
    {P : GlobalCentralTorus.UnramifiedProduct I.M.D DS} (J : P.Indexed)
    (C : CoefficientFamilies.{u,v,w,r} DS) (rM : I.M.Z.unramifiedClasses I.M.V S → ℂ)
    (γ : A.D.Γ) : ℂ :=
  ∑ᶠ μ, I.resΓ γ μ * J.leviEndoscopicCoefficient C rM μ

open Classical in
/-- The term of the proper Levi subgroup `L.levi i` in (10.11), without the factor
`|W^M_0| |W^G_0|⁻¹`: `Σ_{ℓ ∈ L^V_ell(M,S)} b^M_ell(δ_M ℓ) s^G_M(ℓ) = Σ_ν res(δ, ν) Σ_ℓ b^M_ell(νℓ) s^G_M(ℓ)`
if `δ` lies in `Δ(G,V,ζ) = L.Δ`, and `0` otherwise (STF I, p. 137). -/
def OrbitalLevis.stableTerm (L : OrbitalLevis A) (i : L.Index) {S : Finset (Place F)}
    {TS : GeometricTests (L.levi i).M.ζ S} {DS : DistributionBasis (L.levi i).M.ζ S TS}
    {P : GlobalCentralTorus.UnramifiedProduct (L.levi i).M.D DS} (J : P.Indexed)
    (C : CoefficientFamilies.{u,v,w,r} DS)
    (h : (L.levi i).M.G.toMultipleGroup.IsQuasiSplit) (sM : J.Stable → ℂ) (δ : A.D.ΔE) : ℂ :=
  if δ ∈ L.Δ then ∑ᶠ ν, (L.levi i).resΔ δ ν * J.leviStableCoefficient C h sM ν else 0

/-- The last step of the calculation of (10.13) for one Levi subgroup `M` (STF I, pp. 140–141):
`Σ_{M' ∈ 𝓔_ell(M,V)} ι(M,M') Σ_{δ'_S} b^{M̃'}_ell(δ'_S) r^G_M(δ'_S, f)
  = Σ_γ (Σ_{k ∈ K^{V,E}_ell(M,S)} a^{M,E}_ell(γk) r^G_M(k)) f_M(γ)`.

Here `G` is the Levi subgroup, with bases `DV` on `V` and `DS` on `S`, `C` its coefficient
families on `S`, `rM` the function `r^G_M(k)` and `g` the test `f_M`. The hypotheses are:
* product transfer: `Δ(δℓ, γk) = Δ(δ, γ) Δ(ℓ, k)`, and an element of the extended endoscopic
  basis for `S` that is not a product has zero transfer coefficient at every product;
* the support conditions `C.EllipticInputs` on the elliptic coefficients on `S`;
* Proposition 8.1: `r^G_M(ℓ) = 0` for the image `δℓ` of an element of an auxiliary group of a
  datum `M'` outside `𝓔_ell(M,V)`;
* Global Theorem 1(b) for quasisplit `M` on `S`, on admissible elements, as in
  `CoefficientFamilies.EllipticComparison`;
* `S` is large: an element `δℓ` of `Δ^E_ell(M,S,ζ)` with `r^G_M(ℓ) g^E(δ) ≠ 0` is admissible;
* the three expansions involved have finitely many nonzero terms. -/
def LeviEndoscopicRegroupingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : GlobalCentralTorus.UnramifiedProduct DV DS} (J : P.Indexed)
    (C : CoefficientFamilies.{u,v,w,r} DS) (unram : C.proper.reps.Index → Prop)
    (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space),
    (∀ d l e k, DS.transfer (J.productE d l) (J.product e k) =
      DV.transfer d e * J.transferRow l k) →
    (∀ d', (∀ d l, J.productE d l ≠ d') → ∀ e k, DS.transfer d' (J.product e k) = 0) →
    C.EllipticInputs →
    (∀ x : C.proper.Pair, ¬ unram x.1 → ∀ d l,
      (C.proper.aux x.1).image x.2 = some (J.productE d l) → J.leviTransferred rM l = 0) →
    (∀ (h : G.toMultipleGroup.IsQuasiSplit), ∀ δ ∈ C.ΔEell, DS.admissibleΔE δ → δ ∉ C.Δell →
      C.bEll h δ = 0) →
    (∀ d l, J.productE d l ∈ C.ΔEell → J.leviTransferred rM l * DV.endoscopic d g ≠ 0 →
      DS.admissibleΔE (J.productE d l)) →
    {y : DV.Γ × Z.unramifiedClasses V S |
      C.aEndEll (J.product y.1 y.2) * rM y.2 * DV.invariant y.1 g ≠ 0}.Finite →
    {x : C.proper.Pair | C.lower .elliptic x *
      ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g) ≠ 0}.Finite →
    (∀ h : G.toMultipleGroup.IsQuasiSplit,
      {d | C.bEll h d * J.leviEndoscopicValue rM g d ≠ 0}.Finite) →
    J.leviDatumSum C unram rM g = ∑ᶠ e, J.leviEndoscopicCoefficient C rM e * DV.invariant e g

end Langlands.Stabilization.Geometric
