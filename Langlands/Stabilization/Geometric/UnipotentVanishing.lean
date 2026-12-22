import Langlands.Stabilization.Geometric.ParabolicReduction

/-!
# Vanishing of the sums of translated unipotent terms

J. Arthur, *A stable trace formula III. Proof of the main theorems* (2003), §9, pp. 128–129.
Once Local Theorem 1′ holds, the parabolic terms of §2 vanish. Corollary 5.2 at the minimal Levi
subgroup gives the spectral identities (9.1) and (9.2), and so the discrete terms in
Proposition 2.2 vanish too. What is left of (2.4) and (2.5) are the identities (9.3) and (9.4).

Local Theorem 1′, the global induction hypothesis (1.4) at proper Levi subgroups, (9.1),
(9.2) and the regrouping of the discrete parts by the norm of the imaginary part of the
infinitesimal character enter as hypotheses at the test function `f`.
-/

open Langlands.Global

universe u v w r v₁ w₁ r₁ v₂ w₂ r₂ n

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus GlobalCentralTorus.UnramifiedProduct DistributionBasis GeometricRange

/-- The vanishing of `I^E_par(f) - I_par(f)` (STF III, p. 128).

The hypotheses, in order: for every proper Levi subgroup `M`, `a^{M,E}(γ) = a^M(γ)` (from the
global induction hypothesis (1.4)); `a^M(γ)` vanishes off `Γ(M,V,ζ)`; and Local Theorem 1′(a),
`I^E_M(γ,f) = I_M(γ,f)` for `γ ∈ Γ(M,V,ζ)`. -/
def EndoscopicParabolicVanishingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} {V : Finset (Place F)} {TV : GeometricTests ζ V}
    (Par : ParabolicTerms.{u,v,w,r} TV) (f : TV.space),
    (∀ (M : Par.Levi) (γ : (Par.term M).basis.Γ),
      (Par.term M).coefficients.aEnd γ = (Par.term M).coefficients.a γ) →
    (∀ (M : Par.Levi) (γ : (Par.term M).basis.Γ), γ ∉ (Par.term M).basis.Γorb →
      (Par.term M).coefficients.a γ = 0) →
    (∀ (M : Par.Levi), ∀ γ ∈ (Par.term M).basis.Γorb,
      (Par.term M).endoscopicWeighted γ f = (Par.term M).weighted γ f) →
    Par.endoscopicPar f = Par.invariantPar f

/-- The vanishing of `S^G_par(f)` for quasisplit `G` and unstable `f` (STF III, p. 128).

`Pr M` marks the endoscopic data of `M` equal to the quasisplit inner form `M*`. The hypotheses,
in order: `f` is unstable; the two assertions of Local Theorem 1′(b): `S^G_M(M',δ',·)` vanishes
unless `M' = M*`, and `S^G_M(M*,δ,·)` is stable, so it vanishes on unstable functions. The
conclusion holds for every choice of `Pr`. -/
def StableParabolicVanishingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} {V : Finset (Place F)} {TV : GeometricTests ζ V}
    (DV : DistributionBasis ζ V TV) (Par : ParabolicTerms.{u,v,w,r} TV)
    (Pr : ∀ M : Par.Levi, (Par.term M).Endo → Prop) (f : TV.space),
    f ∈ DV.stablyNull →
    (∀ (M : Par.Levi) (e : (Par.term M).Endo), ¬ Pr M e →
      ∀ δ, ((Par.term M).endo e).stableWeighted δ = 0) →
    (∀ (M : Par.Levi) (e : (Par.term M).Endo), Pr M e →
      ∀ δ, ∀ g ∈ DV.stablyNull, ((Par.term M).endo e).stableWeighted δ g = 0) →
    Par.stablePar f = 0

/-- The identity (9.3) of STF III:
`Σ_{z ∈ Z(G)^-_{V,o}} (I^E_{z,unip}(f,S) - I_{z,unip}(f,S)) = 0`.

The hypotheses, in order: those of `EndoscopicParabolicReductionStatement` (Proposition 2.2(a));
those of `EndoscopicParabolicVanishingStatement`; the regrouping
`I_{t,disc}(f) = Σ_{ν : ‖Im ν‖ = t} I_{ν,disc}(f)` and its endoscopic analogue; and (9.1),
`I^E_{ν,disc}(f) = I_{ν,disc}(f)` for every `ν`. Here `ν` ranges over a type `N` with the
function `imNorm ν = ‖Im ν‖`. -/
def EndoscopicUnipotentVanishingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z V TV.space) (J : DV.CentralJordan Q hT) (u : P.tests)
    (Par : ParabolicTerms.{u,v₂,w₂,r₂} TV) (IT ITE : TV.space → ℂ)
    (Idisc IdiscE : ℝ → TV.space → ℂ) {N : Type n} (imNorm : N → ℝ)
    (Inu InuE : N → TV.space → ℂ) (f : TV.space),
    IT f = Par.invariantPar f + ∑ᶠ γ, CV.invariantTerm orbital f γ →
    ITE f = Par.endoscopicPar f + ∑ᶠ γ, CV.endoscopicTerm orbital f γ →
    (Function.support (CV.invariantTerm orbital f)).Finite →
    (Function.support (CV.endoscopicTerm orbital f)).Finite →
    (∀ γ : DV.Γ, CV.aEnd γ - CV.a γ =
      CV.ΓEell.indicator (I.aEndEllS C u) γ - DV.Γell.indicator (I.aEllS C u) γ) →
    (∀ (z : Q.BoundedQuotient Z V) (α : DV.Γ), α ∈ DV.Γunip →
      (J.translate z α ∈ CV.ΓEell ↔ α ∈ CV.ΓEell)) →
    (∀ e ∈ CV.ΓEell, ¬ J.IsCentral e →
      I.aEndEllS C u e = DV.Γell.indicator (I.aEllS C u) e) →
    (∀ (z : Q.BoundedQuotient Z V), ∀ α ∈ CV.ΓEunip,
      I.aEndEllS C u (J.translate z α) - DV.Γell.indicator (I.aEllS C u) (J.translate z α) =
        I.aEndUnipS C u α - DV.Γell.indicator (I.aUnipS C u) α) →
    (CV.ΓEell ∩ Function.support fun e => I.aEndEllS C u e * DV.invariant e f).Finite →
    (DV.Γell ∩ Function.support fun e => I.aEllS C u e * DV.invariant e f).Finite →
    (∀ z : Q.BoundedQuotient Z V, (CV.ΓEunip ∩ Function.support fun α =>
      I.aEndUnipS C u α * DV.invariant α (Q.classTranslate TV hT z f)).Finite) →
    (∀ z : Q.BoundedQuotient Z V, (DV.ΓellUnip ∩ Function.support fun α =>
      I.aUnipS C u α * DV.invariant α (Q.classTranslate TV hT z f)).Finite) →
    HasSum (fun t => IdiscE t f - Idisc t f) (ITE f - IT f) →
    Summable (fun t => ‖IdiscE t f - Idisc t f‖) →
    (∀ (M : Par.Levi) (γ : (Par.term M).basis.Γ),
      (Par.term M).coefficients.aEnd γ = (Par.term M).coefficients.a γ) →
    (∀ (M : Par.Levi) (γ : (Par.term M).basis.Γ), γ ∉ (Par.term M).basis.Γorb →
      (Par.term M).coefficients.a γ = 0) →
    (∀ (M : Par.Levi), ∀ γ ∈ (Par.term M).basis.Γorb,
      (Par.term M).endoscopicWeighted γ f = (Par.term M).weighted γ f) →
    (∀ t, Idisc t f = ∑ᶠ ν ∈ {ν | imNorm ν = t}, Inu ν f) →
    (∀ t, IdiscE t f = ∑ᶠ ν ∈ {ν | imNorm ν = t}, InuE ν f) →
    (∀ ν, InuE ν f = Inu ν f) →
    ∑ᶠ z : Q.BoundedQuotient Z V, (I.translateEndoscopicUnipotentForm C Q hT CV u z f -
      I.translateUnipotentForm C Q hT u z f) = 0

/-- The identity (9.4) of STF III: for quasisplit `G` and unstable `f`,
`Σ_{z ∈ Z(G)^-_{V,o}} S^G_{z,unip}(f,S) = 0`.

The hypotheses, in order: those of `StableParabolicReductionStatement` (Proposition 2.2(b));
the two assertions of Local Theorem 1′(b) as in `StableParabolicVanishingStatement`; the
regrouping `S^G_{t,disc}(f) = Σ_{ν : ‖Im ν‖ = t} S^G_{ν,disc}(f)`; and (9.2),
`S^G_{ν,disc}(f) = 0` for every `ν`. -/
def StableUnipotentVanishingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z V TV.space) (J : DV.CentralJordan Q hT)
    (h : G.toMultipleGroup.IsQuasiSplit) (u : P.tests)
    (Par : ParabolicTerms.{u,v₂,w₂,r₂} TV) (Pr : ∀ M : Par.Levi, (Par.term M).Endo → Prop)
    (SG : TV.space → ℂ) (Sdisc : ℝ → TV.space → ℂ) {N : Type n} (imNorm : N → ℝ)
    (Snu : N → TV.space → ℂ) (f : TV.space),
    f ∈ DV.stablyNull →
    SG f = Par.stablePar f + ∑ᶠ δ, CV.residualTerm orbital f δ →
    (∀ δ : DV.ΔE, δ ∉ DV.Δ → CV.b h δ = CV.ΔEell.indicator (I.bEllS C h u) δ) →
    (∀ (z : Q.BoundedQuotient Z V) (β : DV.ΔE), β ∈ DV.ΔEunip →
      (J.translateE z β ∈ CV.ΔEell ↔ β ∈ CV.ΔEell)) →
    (∀ d ∈ CV.ΔEell, d ∉ DV.Δ → ¬ J.IsCentralE d → I.bEllS C h u d = 0) →
    (∀ (z : Q.BoundedQuotient Z V), ∀ β ∈ CV.ΔEunip, J.translateE z β ∉ DV.Δ →
      I.bEllS C h u (J.translateE z β) = I.bUnipS C h u β) →
    (CV.ΔEell ∩ Function.support fun d => I.bEllS C h u d * DV.endoscopic d f).Finite →
    HasSum (fun t => Sdisc t f) (SG f) →
    Summable (fun t => ‖Sdisc t f‖) →
    (∀ (M : Par.Levi) (e : (Par.term M).Endo), ¬ Pr M e →
      ∀ δ, ((Par.term M).endo e).stableWeighted δ = 0) →
    (∀ (M : Par.Levi) (e : (Par.term M).Endo), Pr M e →
      ∀ δ, ∀ g ∈ DV.stablyNull, ((Par.term M).endo e).stableWeighted δ g = 0) →
    (∀ t, Sdisc t f = ∑ᶠ ν ∈ {ν | imNorm ν = t}, Snu ν f) →
    (∀ ν, Snu ν f = 0) →
    ∑ᶠ z : Q.BoundedQuotient Z V, I.translateStableUnipotentForm C Q hT CV h u z f = 0

/-- The parabolic vanishings of p. 128 and the identities (9.3) and (9.4) of STF III. -/
def UnipotentVanishingStatement : Prop :=
  EndoscopicParabolicVanishingStatement.{u,v₂,w₂,r₂} ∧
    StableParabolicVanishingStatement.{u,v₂,w₂,r₂} ∧
    EndoscopicUnipotentVanishingStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂,n} ∧
    StableUnipotentVanishingStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂,n}

end Langlands.Stabilization.Geometric
