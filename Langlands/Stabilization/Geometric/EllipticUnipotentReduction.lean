import Langlands.Stabilization.Geometric.CentralJordan
import Langlands.Stabilization.Geometric.UnipotentTranslates

/-!
# Reduction of the elliptic forms to central translates of unipotent forms

J. Arthur, *A stable trace formula III. Proof of the main theorems* (2003), Lemma 2.1, pp. 16–18.
The two statements below are parts (a) and (b) of the lemma. The inputs from
*A stable trace formula II* (Proposition 2.1 on the noncentral terms and the central case of
Corollary 2.2) enter as hypotheses on the coefficients at `V`, together with the finiteness of
the sums involved.
-/

open Langlands.Global

universe u v w r v₁ w₁ r₁

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus GlobalCentralTorus.UnramifiedProduct DistributionBasis

/-- Lemma 2.1(a) of STF III:
`I^E_ell(f,S) - I_ell(f,S) = Σ_{z ∈ Z(G)^-_{V,o}} (I^E_{z,unip}(f,S) - I_{z,unip}(f,S))`.

The hypotheses, in order: the extended elliptic set at `V` is stable under the central
translation of unipotent elements; STF II Proposition 2.1(a) at `V` (for `γ` not of the form
`zα`, `a^{G,E}_ell(γ,S) = a^G_ell(γ,S)`, the latter zero off `Γ_ell(G,V,ζ)`); the central case
of STF II Corollary 2.2(a) at `V`
(`a^{G,E}_ell(zα,S) - a^G_ell(zα,S) = a^{G,E}_unip(α,S) - a^G_unip(α,S)`); and the finiteness of
the sums defining `I^E_ell(f,S)`, `I_ell(f,S)`, `I^E_unip(f_z,S)` and `I_unip(f_z,S)`. -/
def EndoscopicEllipticReductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z V TV.space) (J : DV.CentralJordan Q hT) (u : P.tests)
    (f : TV.space),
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
    I.endoscopicEllipticForm C CV u f - I.ellipticForm C u f =
      ∑ᶠ z : Q.BoundedQuotient Z V, (I.translateEndoscopicUnipotentForm C Q hT CV u z f -
        I.translateUnipotentForm C Q hT u z f)

/-- Lemma 2.1(b) of STF III: for quasisplit `G` and `f` in the kernel of the stable orbital
evaluation, `S^G_ell(f,S) = Σ_{z ∈ Z(G)^-_{V,o}} S^G_{z,unip}(f,S)`.

The hypotheses, in order: `f` is unstable; the extended elliptic set `Δ^E_ell(G,V,ζ)` is stable
under the central translation of unipotent elements; STF II Proposition 2.1(b) at `V`
(`b^G_ell(δ,S) = 0` for `δ` outside `Δ_ell(G,V,ζ)` not of the form `zβ`); the central case of
STF II Corollary 2.2(b) at `V` (`b^G_ell(zβ,S) = b^G_unip(β,S)` for `zβ` outside
`Δ_ell(G,V,ζ)`); and the finiteness of the sum defining `S^G_ell(f,S)`. -/
def StableEllipticReductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)
    (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z V TV.space) (J : DV.CentralJordan Q hT)
    (h : G.toMultipleGroup.IsQuasiSplit) (u : P.tests) (f : TV.space),
    f ∈ DV.stablyNull →
    (∀ (z : Q.BoundedQuotient Z V) (β : DV.ΔE), β ∈ DV.ΔEunip →
      (J.translateE z β ∈ CV.ΔEell ↔ β ∈ CV.ΔEell)) →
    (∀ d ∈ CV.ΔEell, d ∉ DV.Δ → ¬ J.IsCentralE d → I.bEllS C h u d = 0) →
    (∀ (z : Q.BoundedQuotient Z V), ∀ β ∈ CV.ΔEunip, J.translateE z β ∉ DV.Δ →
      I.bEllS C h u (J.translateE z β) = I.bUnipS C h u β) →
    (CV.ΔEell ∩ Function.support fun d => I.bEllS C h u d * DV.endoscopic d f).Finite →
    I.stableEllipticForm C CV h u f =
      ∑ᶠ z : Q.BoundedQuotient Z V, I.translateStableUnipotentForm C Q hT CV h u z f

/-- Both parts of Lemma 2.1 of STF III. -/
def EllipticUnipotentReductionStatement : Prop :=
  EndoscopicEllipticReductionStatement.{u,v,w,r,v₁,w₁,r₁} ∧
    StableEllipticReductionStatement.{u,v,w,r,v₁,w₁,r₁}

end Langlands.Stabilization.Geometric
