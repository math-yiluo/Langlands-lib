import Langlands.Stabilization.Global.HeckeFactorOccurrence

/-! # Local factors from a nonzero symmetric test action -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Archimedean

namespace Langlands.Stabilization.Global

universe w i k z d a₁ b₁ c₁ y

/-- A nonzero symmetric test action gives nonzero products for every split place.
Applied on the spectrum with outside fixed vectors, this supplies the individual
local factors under local exhaustion. -/
def HeckeFactorDetectionStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G}
    {M : HaarData (AdelicGroupPoints F G)} (R : TestAction.{z} M (D.symmetric σ)),
    IsTopologicallyIrreducible R.π → R.PreservesInner → ∀ p, R.act p ≠ 0 →
    ∀ v : Place F, D.Splits σ v →
      let π := R.π.comp (ofPlace F G v)
      ∃ (x : PlaceGroupPoints F G v) (y : awayKernel F G {v})
        (f : D.symmetric σ),
        f.val = HeckeData.multiplyAt v (fun a => p.val (ofPlace F G v a * y.val))
          (fun b => p.val (ofPlace F G v x * b.val)) ∧
        R.act f ≠ 0 ∧ ∃ A B : R.V →L[ℂ] R.V,
          (∀ T : R.V →L[ℂ] R.V, (∀ g, Commute T (π g)) → Commute A T) ∧
            (∀ g, Commute B (π g)) ∧ R.act f = A * B) ∧
  (HeckeFactorOccurrenceStatement.{w,i,k,z,d,a₁,b₁,c₁,y} →
    ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : HeckeData F G} {X : FamilySystem.{w,i,0} D L a}
    {E : FamilySystem.PositiveExpansion.{w,i,0,k,z} X}
    (K : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)
    (C : ∀ e, K.CompactCoordinates e), K.CoordinateData C →
    (∀ l : K.fixedLabels, (E.rep l.val).PreservesInner) →
    (∀ l : K.fixedLabels, ∃ f, (E.rep l.val).act f ≠ 0) →
    (∀ v e, (K.P v).Exhausts.{z,d,a₁,b₁,c₁} (K.loc v e)) → K.SingleFactors C)

end Langlands.Stabilization.Global
