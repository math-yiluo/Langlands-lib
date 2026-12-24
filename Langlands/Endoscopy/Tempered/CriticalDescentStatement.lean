import Langlands.Endoscopy.Tempered.CriticalRealizationStatement
import Langlands.Stabilization.StandardModel.FibreDescent
import Langlands.Stabilization.StandardModel.RankOneCover

/-! # Choice and descent of the ordinary comparison fibres at a critical lift -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open MokComponents WeakGlobalization Generic Parameter Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ M
open FibreComparison Global.HeckeData

/-- Choose normalizer fibres at the same global parameter that supplies the component forms.
Only one regular product is required in each fibre with a regular class. -/
def CriticalDescentStatement : Prop :=
  FibreDescentStatement.{U₁,V₁} → TorusComparisonStatement → RankOneStatement.{U₁,V₁} →
  RankOneCoverStatement → FixedTorusStatement → ParameterImageStatement.{U₁,V₁,0} →
  ∀ (h : SigmaStatement) {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group)
    (A : E.Realization J e ξ) (_T : A.Selection),
    let ψ := CriticalRow.genericImage (datumLGroup (J.datum e.val)) ξ
    ∀ X : ComponentForms ψ (H.Y e.val).D (J.σ e.val) E.places.u₀,
      (E.regime ≠ .regular → Nonempty (RankOneCover ψ.centralizer)) →
      (E.regime = .regular → Nonempty (TorusChart (neutral X.barred.group))) ∧
      (E.regime ≠ .regular → Nonempty (RankOneBlock X.barred.group)) ∧
      ∃ W : ∀ x : ψ.Components,
          WeylFibre X.barred.group (X.barred.component (ψ.barredEquiv X.barred x)),
        (∀ x, FibreDescent.AtMostOneRegular (W x)) ∧
        ∀ (op : ∀ x, (W x).W → J.system.Test e.val → ℂ)
          (endo : ψ.Components → ComplexGL X.barred.m → J.system.Test e.val → ℂ)
          (hs : FinitePlaceProductStatement),
          let F : Fibres X := ⟨W, fun x => X.barred.ellReps h.1 (ψ.barredEquiv X.barred x),
            fun x => X.barred.ellReps_spec h.1 (ψ.barredEquiv X.barred x), op, endo⟩
          (∀ x, (∃ w, ((W x).action w - 1).det ≠ 0) →
            ∃ w, ((W x).action w - 1).det ≠ 0 ∧ ∃ L : J.system.Test e.val →ₗ[ℂ] ℂ,
              op x w = L ∧ ∀ f g, L ((H.Y e.val).D.prodAt (J.σ e.val) (.inr E.places.u₀)
                X.split f g) = X.opHere x f * X.opAway x g) →
          (∀ x, (F.reps x).Nonempty → Nonempty (FibreDescent.Endoscopic (Z := H.Y e.val) X F x)) →
          Descends X hs F

end Langlands.Endoscopy.Tempered
