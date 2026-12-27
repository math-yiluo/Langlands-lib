import Langlands.Stabilization.StandardModel.DoubledFamilies
import Langlands.Endoscopy.Tempered.CriticalWeightsStatement
import Langlands.Endoscopy.Tempered.CriticalLabelsStatement
import Langlands.Stabilization.StandardModel.EllipticFamilies
import Langlands.Stabilization.StandardModel.FamilyCofinal

/-! # The two terms of a singleton comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data MokComponents
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality
open TwistedBalance CriticalBalance EllipticFamilies
open Langlands.GroupScheme

universe B I U₁ V₁ t l z y M d₁ a₁ b₁ c₁ y₁ n₁ g₁

/-- Both projections of one doubled pair. In the unitary case the two
isomorphisms exist and each choice gives the corresponding pair. -/
def DoubleAt (C Cv : ComponentTerms.{0,0}) (unitary : Prop) : Prop :=
  (∃ A : ArthurSummed.DoubledPair.{0,0,0,0,M,M,0,0,t,l,z}, A.C = C ∧ A.Cv = Cv) ∧
  (unitary → Nonempty (Case1 1 1 ≃* C.S) ∧ Nonempty (Case2 1 ≃* Cv.S) ∧
    ∀ (loc : Case1 1 1 ≃* C.S) (locV : Case2 1 ≃* Cv.S),
    ∃ A : MokSummed.DoubledPair.{0,0,M,M,0,0,t,l,z},
      (⟨A.C, A.loc⟩ : LabelledTerms (odd1 1 1)) = ⟨C, loc⟩ ∧
      (⟨A.Cv, A.locV⟩ : LabelledTerms (odd2 1)) = ⟨Cv, locV⟩)

set_option maxHeartbeats 1600000 in
/-- A single double plane and its connected rank-one companion on the same
family. The place condition belongs to the plane even when the desired
projection is the one on the companion. -/
def CriticalDoubleStatement : Prop :=
  FamilyHeckeStatement.{B,M,U₁,U₁,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁} →
  FamilyHeckeLemmas.{B,M,U₁,U₁,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁} →
  FamilyCofinalStatement.{B,M,U₁,U₁,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁} →
  FamilyCofinalLemmas.{B,M,U₁,U₁,V₁,d₁,a₁,b₁,c₁,y₁,n₁} →
  FamilyPlaceStatement.{U₁,V₁,I,t,l,z,y,U₁,M,0,M,M,M,0} →
  CriticalPlaceStatement.{U₁,V₁,I,t,l,z,y} → TwoPlaceProductStatement →
  LiftedPacketStatement.{t,l,z,y} → CriticalComponentsStatement.{U₁,V₁,I} →
  ComponentSignsStatement.{U₁,V₁,I} → TorusEllipticStatement.{I} →
  BarredWeightsStatement.{U₁,V₁,I} → CriticalCoefficientsStatement.{U₁,V₁} →
  KerOneStatement → KappaOrdersStatement.{U₁} → PlaneWeightsStatement.{U₁,V₁,I} →
  PlaneBlocksStatement.{U₁,V₁,I} → RankOneStatement.{U₁,V₁} →
  CriticalLabelsStatement.{I} → MokSignsStatement.{I,I} →
  CriticalBalanceStatement.{B,M,U₁,U₁,V₁} → EllipticFamiliesStatement.{B,M,U₁,V₁,t,l,z} →
  DoubledFamiliesStatement.{B,M,U₁,V₁,t,l,z} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0}) (σ : SigmaStatement)
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{B}} {n : ℕ} {Z : HeckeStage F} {Idx : Type M}
    {H : HeckeSystem Z Idx} {D : HeckeParameter Z K A n} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (φ : LinearParameters A n)
    (e v : J.simple) (Ac : Coefficient.GlobalData F (J.datum e.val))
    (Av : Coefficient.GlobalData F (J.datum v.val))
    {R : Type V₁} [Group R] {Rv : Type V₁} [Group Rv]
    {ψ : ParameterImage (datumLGroup (J.datum e.val)) R}
    {ψv : ParameterImage (datumLGroup (J.datum v.val)) Rv} {p pv : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (H.Y e.val).D (J.σ e.val) p)
    (Xv : ComponentForms ψv (H.Y v.val).D (J.σ v.val) pv)
    (Q : CriticalPlace.{U₁,V₁,t,l,z,y} X q)
    {J₀ : Type I} [Fintype J₀] (S : Signs J₀) (d : Determinants S ψ) (i : J₀),
    (∀ j, j = i) → S.Pattern .regular → (S.special = true → Even (S.dim i)) →
    PlaneBlocks S ψ → Rotations d → Q.KernelCondition d → Q.Realizes →
    Q.packet.Spectrum → Q.packet.RelativeLabels → ψ.Generic → ψv.Generic →
    StandardModel.SimpleTwist Ac → StandardModel.SimpleTwist Av → InnerLifts ψ → InnerLifts ψv →
    RankOneBlock Xv.barred.group → neutral ψv.centralizer = ψv.centralizer →
    ∀ (M₀ : ∀ g : J.simple, J.system.Test g.val →ₗ[ℂ] ℂ),
    e.val ≠ v.val → Balanced J φ M₀ → ClassicalComparison J φ M₀ hs ha σ e Ac X →
    ClassicalComparison J φ M₀ hs ha σ v Av Xv → Away J φ M₀ {e.val, v.val} →
    let t₀ := D.t φ
    let c₀ := D.c φ
    ∀ (res : J.Resolutions) (U₀ : Finset J.simple) (cov : FamilyTraces.Covers J t₀ c₀ U₀),
    H.Admissible → H.SymmetricTransfer J.σ → J.system.Lifts e.val → J.system.Lifts v.val →
    res.SpectralBounds t₀ c₀ → (∀ b, (H.Y b).D.X = ⊥) →
    (∀ b : J.simple, (J.stage b).D.Covers (H.M b.val).T.transfer.val t₀ c₀) →
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    FamilySystem.AtPlace.Inducing.{U₁,M,0,0,0,0,t,l,z,y,y₁,n₁,g₁} Y →
    ∀ (U : CompanionAction.{0} (J.volume v.val) ((H.Y v.val).D.symmetric (J.σ v.val)))
      (Bv : U.Decomposition.{0,M}), IsConnectedReductive (H.Y v.val).G → U.induction.PreservesInner →
    (∀ f g, U.levi ((H.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.endoHere 1 f * Xv.endoAway 1 g) →
    (∀ f g, U.twisted ((H.Y v.val).D.prodAt (J.σ v.val) (.inr pv) Xv.split f g) =
      Xv.opHere 1 f * Xv.opAway 1 g) →
    (∀ he : Function.Surjective (J.system.member e.val), ∃ π : J.Models t₀ c₀,
      let T := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π
      FamilyCompanion.FiniteRange T v.val U ∧
      ∀ πv : FamilyCompanion.Models T v.val U Bv, FamilyCompanion.OnSummands T v.val U Bv πv →
      FamilyTraces.FactorPlaces.{M,U₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁} H J.datum J.ell J.σ Y
        (FamilyCompanion.expansion T v.val U hs Xv 1 Bv πv)) →
    DoubleAt.{t,l,z,M} (X.terms hs ha) (Xv.terms hs ha)
      (S.special = false ∧ ∀ b ∈ U₀, H.iota b.val = 1 / 2)

end Langlands.Endoscopy.Tempered
