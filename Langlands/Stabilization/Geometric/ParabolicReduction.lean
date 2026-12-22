import Langlands.Stabilization.Geometric.ParabolicForms
import Langlands.Stabilization.Geometric.GeometricForms
import Langlands.Stabilization.Geometric.CentralJordan
import Langlands.Stabilization.Geometric.UnipotentTranslates

/-!
# Reduction of the parabolic terms to discrete and unipotent terms

J. Arthur, *A stable trace formula III. Proof of the main theorems* (2003), Proposition 2.2,
pp. 19–22. The two statements below are parts (a) and (b) of the proposition. The geometric
expansions of *A stable trace formula I*, the coefficient identities that the global induction
hypothesis (1.4) gives, the inputs of Lemma 2.1, and the spectral reduction of the trace
formulas to their discrete parts enter as hypotheses at the test function `f`.
-/

open Langlands.Global

universe u v w r v₁ w₁ r₁ v₂ w₂ r₂

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus GlobalCentralTorus.UnramifiedProduct DistributionBasis GeometricRange

/-- Proposition 2.2(a) of STF III:
`I^E_par(f) - I_par(f) = Σ_t (I^E_{t,disc}(f) - I_{t,disc}(f)) -
  Σ_{z ∈ Z(G)^-_{V,o}} (I^E_{z,unip}(f,S) - I_{z,unip}(f,S))`,
with the sum over `t` absolutely convergent.

The hypotheses, in order: the geometric expansions of `I(f)` and `I^E(f)` (STF I,
Proposition 2.2 and Theorem 10.1(a), with the orbital terms of (2.11) and Lemma 7.2(a)); the
finiteness of the orbital sums; the identity
`a^{G,E}(γ) - a^G(γ) = a^{G,E}_ell(γ,S) - a^G_ell(γ,S)` that (1.4) gives from (2.8) and (10.10)
of STF I; the hypotheses of Lemma 2.1(a); and the spectral reduction
`I^E(f) - I(f) = Σ_t (I^E_{t,disc}(f) - I_{t,disc}(f))` with absolute convergence. -/
def EndoscopicParabolicReductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z V TV.space) (J : DV.CentralJordan Q hT) (u : P.tests)
    (Par : ParabolicTerms.{u,v₂,w₂,r₂} TV) (IT ITE : TV.space → ℂ)
    (Idisc IdiscE : ℝ → TV.space → ℂ) (f : TV.space),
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
    Summable (fun t => ‖IdiscE t f - Idisc t f‖) ∧
      Par.endoscopicPar f - Par.invariantPar f =
        (∑' t, (IdiscE t f - Idisc t f)) -
          ∑ᶠ z : Q.BoundedQuotient Z V, (I.translateEndoscopicUnipotentForm C Q hT CV u z f -
            I.translateUnipotentForm C Q hT u z f)

/-- Proposition 2.2(b) of STF III: for quasisplit `G` and `f` in the kernel of the stable
orbital evaluation,
`S^G_par(f) = Σ_t S^G_{t,disc}(f) - Σ_{z ∈ Z(G)^-_{V,o}} S^G_{z,unip}(f,S)`,
with the sum over `t` absolutely convergent.

The hypotheses, in order: `f` is unstable; the geometric expansion of `S^G(f)` (STF I,
Theorem 10.1(b), with the orbital term of Lemma 7.2(b)); STF I Proposition 10.3(b) and (8.9)
(`b^G(δ) = b^G_ell(δ,S)` for `δ` outside `Δ(G,V,ζ)`); the hypotheses of Lemma 2.1(b) other than
the instability of `f`; and the spectral reduction `S^G(f) = Σ_t S^G_{t,disc}(f)` with absolute
convergence. -/
def StableParabolicReductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z V TV.space) (J : DV.CentralJordan Q hT)
    (h : G.toMultipleGroup.IsQuasiSplit) (u : P.tests)
    (Par : ParabolicTerms.{u,v₂,w₂,r₂} TV) (SG : TV.space → ℂ) (Sdisc : ℝ → TV.space → ℂ)
    (f : TV.space),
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
    Summable (fun t => ‖Sdisc t f‖) ∧
      Par.stablePar f = (∑' t, Sdisc t f) -
        ∑ᶠ z : Q.BoundedQuotient Z V, I.translateStableUnipotentForm C Q hT CV h u z f

/-- Both parts of Proposition 2.2 of STF III. -/
def ParabolicReductionStatement : Prop :=
  EndoscopicParabolicReductionStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂} ∧
    StableParabolicReductionStatement.{u,v,w,r,v₁,w₁,r₁,v₂,w₂,r₂}

end Langlands.Stabilization.Geometric
