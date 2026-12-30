import Langlands.Endoscopy.Tempered.CriticalCoverStatement
import Langlands.Endoscopy.Tempered.CriticalChosenStatement
import Langlands.Endoscopy.Tempered.CriticalSwapStatement

/-! # The paired comparison on the determinant cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global
open Langlands.Global Langlands.Analysis.OperatorIdeals

universe B
universe V₁ t l z y d₁ a₁ b₁ c₁ y₁ n₁ g₁
open MokComponents Coefficient TwistedBalance CriticalBalance EllipticFamilies
open FamilyCompanion ExceptionalExpansion
open Langlands.Archimedean
open Langlands.Endoscopy.Classification
open scoped NumberField
open CriticalTrace Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
universe b₂ z₂ uχ

/-- Use the ordinary tests at the two sites on a fixed cover. The plane
site `e` or the companion `v` can be the distinguished site `j`. In the
unitary case the two product actions supply the centre, outer group and
inner lift conditions. -/
def CriticalPairingStatement : Prop :=
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0})
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{B}} {n : ℕ} {Z : HeckeStage F} {Idx : Type}
    {H : HeckeSystem Z Idx} {D : HeckeParameter Z K A n} {C' : ℝ → H.Classes}
    {V₀ : Type} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (φ : LinearParameters A n)
    (tests : Criteria.{B,V₁} J)
    (e v : J.simple)
    {R : Type V₁} [Group R] {Rv : Type V₁} [Group Rv]
    {ψ : ParameterImage (datumLGroup (J.datum e.val)) R}
    {ψv : ParameterImage (datumLGroup (J.datum v.val)) Rv} {p pv : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (H.Y e.val).D (J.σ e.val) p)
    (Xv : ComponentForms ψv (H.Y v.val).D (J.σ v.val) pv)
    (Q : CriticalPlace.{0,V₁,t,l,z,y} X q)
    (unitary : Prop) {Ω : Type uχ} [AddCommGroup Ω] (χ : SiteParity.Data A J.simple Ω)
    (j : J.simple) (U₀ : Finset J.simple) (C : Cover J φ χ j U₀)
    (Ac : Coefficient.GlobalData F (J.datum e.val)) (Av : Coefficient.GlobalData F (J.datum v.val)),
    e ∈ U₀ → v ∈ U₀ → e.val ≠ v.val →
    (unitary → ClassicalGLTwist N ∧ Swaps (J.datum e.val) ∧ Swaps (J.datum v.val)) →
    (¬unitary → StandardModel.SimpleTwist Ac ∧ StandardModel.SimpleTwist Av ∧
      InnerLifts ψ ∧ InnerLifts ψv) →
    tests.regroup e X → tests.regroup v Xv →
    CriticalTrace.Block.{B,b₂,z₂} J e → CriticalTrace.Block.{B,b₂,z₂} J v →
    Q.packet.Spectrum → Q.packet.RelativeLabels → Nonempty (RankOneBlock Xv.barred.group) →
    neutral ψv.centralizer = ψv.centralizer →
    (let t₀ := D.t φ
    let c₀ := D.c φ
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    FamilySystem.AtPlace.Inducing.{0,0,0,0,0,0,t,l,z,y,y₁,n₁,g₁} Y ∧
    ∃ (U : CompanionAction.{0} (J.volume v.val) ((H.Y v.val).D.symmetric (J.σ v.val)))
      (Bv : U.Decomposition.{0,0}), IsConnectedReductive (H.Y v.val).G ∧ U.induction.PreservesInner ∧
    (∀ f g, U.levi ((H.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.endoHere 1 f * Xv.endoAway 1 g) ∧
    (∀ f g, U.twisted ((H.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.opHere 1 f * Xv.opAway 1 g) ∧
    (∀ he : Function.Surjective (J.system.member e.val), ∃ π : J.Models t₀ c₀,
      let T := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X (C.covers t₀) π
      FamilyCompanion.FiniteRange T v.val U ∧
      ∀ πv : FamilyCompanion.Models T v.val U Bv, FamilyCompanion.OnSummands T v.val U Bv πv →
      FamilyTraces.FactorPlaces.{0,0,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁} H J.datum J.ell J.σ Y
        (FamilyCompanion.expansion T v.val U hs Xv 1 Bv πv))) →
    CriticalTrace.Pair.{B,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂}
      hs ha J φ (tests.chosen χ.character j) e v X Xv Q unitary

end Langlands.Endoscopy.Tempered
