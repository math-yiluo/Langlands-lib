import Langlands.Endoscopy.Cover.TwistedSections
import Langlands.Endoscopy.Cover.RelativeSections

/-! # The ordinary cocycle of the classical matrices from the covered position -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover
open TransferFactor Data Parameter Langlands.GroupTheory

universe u

/-- Compatibility of the relative parameters with a classical third-factor witness.
The first position uses the given maps, the others allow independent conjugations. -/
def RealizesThirdCocycle {Γ Y W B : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup Y] [Group W] [TopologicalSpace W] [Group B] [TopologicalSpace B]
    {ρ : Representation ℤ Γ Y} {q : W →ₜ* Γ} {tr tx tG tH : TwoCocycle ρ}
    (r : ParameterCochain tr q) (u₀ : ParameterCochain tx q)
    (j : AnalyticDual ρ →* B) (g : weilPullback tG q →ₜ* B) (h : weilPullback tH q →ₜ* B)
    (c : W → Multiplicative Y →* ℂˣ) : Prop :=
  (∀ a b, ∃! k : ParameterCochain (tr / tx) q, HasSectionRatio j g h a b k) ∧
  ∃ z : ordinaryCocycles ρ q,
    (∀ w, AnalyticDual.character ρ (z.val w) = c w) ∧
    (∀ a b (k : ParameterCochain (tr / tx) q), HasSectionRatio j g h a b k →
      ∀ w, k.val w * u₀.val w / r.val w = b / a * z.val w * (q w • (b / a)⁻¹)) ∧
    ∀ {S : Type u} [CommGroup S] [TopologicalSpace S]
      (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
      (hd : BoundedCochainLifting ρ q), TorusCoverAt ρ q L hL hd →
    ∀ (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity 2 ℂ),
      Represents ρ x tr → Represents ρ y tx →
      let U := universalTorusExtension ρ q L hL hd
      let R := torusExtension ρ q L hL hd x
      let X := torusExtension ρ q L hL hd y
      let i := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
      let l := toFinitePushout U (universalTorusCentral ρ q L hL hd) y
      let v := pullbackLift R.rightHom X.rightHom i l rfl
      ∃! I, ∀ a b (k : ParameterCochain (tr / tx) q), HasSectionRatio j g h a b k →
        HasRelativeParameter R X v k I

/-- Recover the classical ordinary parameter in analytic coordinates. The corrected
endoscopic section has the inverse of the split parameter on the left. -/
def MatrixPositionStatement : Prop :=
  ComparisonMatricesStatement.{u,u,u,u,u,u} → RelativeSectionsStatement.{u,u,u,u} →
  RelativeCharacterStatement.{u,u,u} → WeilEvaluationStatement.{u,u,u} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {ι ιH : Type u} [Fintype ι] [Fintype ιH]
    (P : RootPairing ι ℤ X Y) (b : P.Base) (PH : RootPairing ιH ℤ X Y) (bH : PH.Base)
    (σ : Representation ℤ Γ X) (ρ : Representation ℤ Γ Y) (q : W →ₜ* Γ)
    (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
    (x : ι → Multiplicative ℂ →* ComplexGL L.n) (xH : ιH → Multiplicative ℂ →* ComplexGL L.n)
    (s₀ sH : W → ComplexGL L.n) (c : W → Multiplicative Y →* ℂˣ),
    IsDeltaIIITwoCocycle D P b PH bH σ ρ q.toMonoidHom χ j x xH s₀ sH c →
    ∃ cG cH : W → ComplexGL L.n,
      let Gcoord := ChiCoordinates L.group P b σ ρ q.toMonoidHom χ j x s₀ cG
      let Hcoord := ChiCoordinates D.group PH bH σ ρ q.toMonoidHom χ j xH sH cH
      (∀ w, cH w = j (c w) * cG w) ∧ (∃ rG mG, Gcoord rG mG) ∧ (∃ rH mH, Hcoord rH mH) ∧
      ∀ rG mG rH mH, Gcoord rG mG → Hcoord rH mH →
      ∀ (tr tx tG tH : TwoCocycle ρ), tr / tx = tG / tH →
      ∀ (r : ParameterCochain tr q) (u₀ : ParameterCochain tx q),
        (∀ w, AnalyticDual.character ρ (r.val w) = rG w / rH w) →
      ∀ (J : AnalyticDual ρ →* L.group), Topology.IsEmbedding J →
        (∀ z, (J z).val = (j (AnalyticDual.character ρ z), 1)) →
      ∀ (g : weilPullback tG q →ₜ* L.group) (h : weilPullback tH q →ₜ* L.group),
        let p := (MonoidHom.snd (ComplexGL L.n) W).comp L.group.subtype
        IsTorusLMap p J g → IsTorusLMap p J h →
        (∀ w, coveredSection g w = mG w * s₀ w) →
        (∀ w, coveredSection h w = j ((AnalyticDual.character ρ (u₀.val w))⁻¹) * (mH w * sH w)) →
        RealizesThirdCocycle r u₀ J g h c

end Langlands.Endoscopy.Cover
