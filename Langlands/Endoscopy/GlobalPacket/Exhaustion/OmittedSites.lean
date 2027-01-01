import Langlands.Stabilization.Global.HeckeParameterForms

/-! # Excluding several simple sites in one positive expansion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 5200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe k i p b m y

/-- A transfer identity with the sites in `D` omitted. The right hand side
uses only the remaining stable forms, including those on product data. -/
def RemainingForms {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} {X : HeckeStage F}
    {Φ : HeckeParameter X E C n} {Idx : Type} {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem X Idx}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily Φ C' L a) (ψ : LinearParameters C n)
    (D : Set Idx) (A : X.U.ClassParts X.D) : Prop :=
  ∀ Y : J.system.Fam, ∃ f : X.D.space, J.system.Matches f Y.val ∧
    Finsupp.mapDomain id (A f) (Φ.c ψ) =
      ∑ e ∈ B.support J.datum J.ell J.σ Y, if e ∈ D then 0 else
        B.iota e * Φ.form (B.M e).T.transfer.val (fun t => C' t e) ψ
          (B.representatives J.datum J.ell J.σ Y e)

/-- Only terms above the omitted sites require regular localizations.
The orbit blocks may also contain terms from other sites. -/
def SiteLocalizations {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} {X : HeckeStage F}
    {Φ : HeckeParameter X E C n} {Idx : Type} {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem X Idx}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily Φ C' L a) (ψ : LinearParameters C n)
    (D : Set Idx) : Prop :=
  let t := Φ.t ψ
  let c := Φ.c ψ
  ∃ M : J.Models t c, ∀ l : J.Index t c, l.1.val ∈ D →
    ∃ K : FamilySystem.PositiveExpansion.Localization.{0,0,0,i,p,b,m,y,0,0} (J.expansion t c M),
      K.Regular ∧ l ∈ K.active

/-- If only discrete traces remain at the omitted sites, the two transfer
identities force every omitted discrete fibre to be empty. -/
def OmittedSitesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} {X : HeckeStage F}
    {Φ : HeckeParameter X E C n} {Idx : Type} {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem X Idx}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily Φ C' L a) (ψ : LinearParameters C n)
    (D : Set Idx) (A : X.U.ClassParts X.D), D ⊆ J.simple → J.Frames →
    ∀ ht : J.Traceable (Φ.t ψ) (Φ.c ψ),
    B.FamilyIdentity J.datum J.ell J.σ id A (C' (Φ.t ψ)) → RemainingForms J ψ D A →
    SiteLocalizations.{k,i,p,b,m,y} J ψ D →
    (∀ j : J.simple, j.val ∈ D → ∀ f : (B.Y j.val).D.space,
      f.val ∈ (B.Y j.val).D.symmetric (J.σ j.val) →
      Φ.form (B.M j.val).T.transfer.val (fun t => C' t j.val) ψ f = J.traceForm ψ ht j f) →
    ∀ j : J.simple, j.val ∈ D → (J.stage j).selected ψ = ∅ ∧ J.traceForm ψ ht j = 0

end Langlands.Endoscopy.GlobalPacket.Exhaustion
