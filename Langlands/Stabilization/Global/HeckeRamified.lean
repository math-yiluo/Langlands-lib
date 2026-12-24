import Langlands.Stabilization.Global.HeckeLocalization
import Langlands.Stabilization.Global.HeckeTensor

/-! # Localization of the integrated characters of a positive expansion -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : HeckeData F G}

namespace HeckeData.ProductAt

variable {τ : HeckeData.Symmetries F G} {S : Finset (Place F)} (M : D.ProductAt τ S)

/-- Translations trivial on `S` and integral elsewhere at the finite places. -/
def outsideUnits : Set (AdelicGroupPoints F G) :=
  {x | x ∈ awayKernel F G S ∧ ∀ p ∉ finitePlacesIn S, atPlace F G (.inr p) x ∈ M.K p}

/-- The central character is unramified on the complementary factor. -/
def CentralUnits : Prop :=
  ∀ z : D.X, infinite F G z.val = 1 →
    (∀ p ∈ finitePlacesIn S, atPlace F G (.inr p) z.val = 1) →
    (∀ p ∉ finitePlacesIn S, atPlace F G (.inr p) z.val ∈ M.K p) → D.χ z = 1

end HeckeData.ProductAt

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a} {E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A}

namespace FamilySystem.PositiveExpansion.Localization

variable (K : Localization.{u,i,r,j,p,w,t,y,k,z} E)

abbrev activeDatum (l : K.active) : K.U := ⟨E.coord l.val, K.unramified l⟩

/-- Evaluation at `v` on the group of the specified local representation. -/
def productPoint (C : ∀ e, K.CompactCoordinates e) (l : K.active)
    (x : AdelicGroupPoints F (A.group (E.coord l.val))) (v : K.S) :
    (K.system v).H ((K.P v).coord (K.label l v)) :=
  cast (congrArg (K.system v).H (K.coordinate l v).symm)
    ((C (K.activeDatum l)).point v (atPlace F _ v.val x))

/-- The outside fixed space, its matrix coefficients, and the normalization
of the pointwise pullbacks relative to the disintegrated measure. -/
structure TensorModel where
  C : ∀ e, K.CompactCoordinates e
  central : ∀ e, (K.B.target e).CentralUnits
  basis : ∀ l : K.active, (E.rep l.val).ProductBasis (fun v => (K.P v).rep (K.label l v))
    (K.B.target (K.activeDatum l)).outsideUnits
    ((A.H (E.coord l.val)).outsideValue (K.B.target (K.activeDatum l)).K (finitePlacesIn K.S))
    (K.productPoint C l)
  normalized : ∀ l : K.active, (∏ v, (C (K.activeDatum l)).scale v) * ((basis l).c : ℂ) = 1
  noFixed : ∀ l ∉ K.active, ∀ h : E.coord l ∈ K.U, ∀ x,
    (E.rep l).Fixed (K.B.target ⟨_, h⟩).outsideUnits x → x = 0

end FamilySystem.PositiveExpansion.Localization

/-- Descent through central shifts, annihilation off the unramified support,
and factorization of the characters on assembled families. -/
def HeckeRamifiedStatement : Prop :=
  HeckeTensorStatement.{z,t} →
  OperatorTraceBasisStatement.{z,max t z} → OperatorTraceBasisStatement.{t,t} →
  OperatorTraceLinearityStatement.{z} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G},
  (∀ {τ : HeckeData.Symmetries F G} {S : Finset (Place F)} (M : D.ProductAt τ S),
    M.CentralUnits →
    (∀ x z, D.OutsideShift M.K (finitePlacesIn S) x z →
      D.outsideValue M.K (finitePlacesIn S) x = ((D.χ z)⁻¹ : ℂˣ).val) ∧
    (∀ f g, M.Represents f g → TestAction.Invariant M.outsideUnits g)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {A : FamilySystem.{u,i,r} D L a} {E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A}
    (K : FamilySystem.PositiveExpansion.Localization.{u,i,r,j,p,w,t,y,k,z} E),
    K.TensorModel →
    (∀ X Y, K.assemble X Y → ∀ l ∉ K.active,
      (E.rep l).act (A.member (E.coord l) Y) = 0) ∧ K.SpectralProducts

end Langlands.Stabilization.Global
