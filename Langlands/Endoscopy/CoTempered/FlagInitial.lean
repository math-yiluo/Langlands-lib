import Langlands.Endoscopy.CoTempered.FlagSixMeasures
import Langlands.Endoscopy.CoTempered.FlagFromSource

/-! # Source integral tests at six rational flags -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

open FlagLiftProducts
local notation "Y" => H.diagram
local notation "M₀" => (Y).P₂.D.M
local notation "a₀" => (Y).reorder.change.w
local notation "b₀" => (Y).long.change.w
local notation "s₀" => (Y).sorted.change.w
local notation "a₁" => (Y).reorder'.change.w
local notation "l₀" => FlagLiftProducts.join (a₀) (b₀)
local notation "l₁" => FlagLiftProducts.join (s₀) (a₁)
local notation "Λ" => Parameters X.b k

/-- Only raw integral formulas and scalar identities in the original Levi coordinates.
Each comparison is made near its own initial point. -/
structure InitialTests (J : ∀ p, SameLeviFamily M₀ (H.sourceRep p))
    (R : Λ → LeviParabolic M₀ → LeviParabolic M₀ → ℂ) (κ : Λ → ℂ) : Prop where
  a : H.sixMeasures.reorder.FirstTest J R 1
  b : H.sixMeasures.long.LaterTest (a₀) (π := H.sourceRep) J R 1
  c : H.sixMeasures.bottom.LaterTest (l₀) (π := H.sourceRep) J R κ
  s : H.sixMeasures.sorted.FirstTest J R κ
  a' : H.sixMeasures.reorder'.LaterTest (s₀) (π := H.sourceRep) J R 1
  b' : H.sixMeasures.long'.LaterTest (l₁) (π := H.sourceRep) J R 1

variable {H}

/-- Use the one compact lift and the computed quotient measures at all six steps. -/
def InitialTests.entries {J : ∀ p, SameLeviFamily M₀ (H.sourceRep p)}
    {R : Λ → LeviParabolic M₀ → LeviParabolic M₀ → ℂ} {κ : Λ → ℂ}
    (T : H.InitialTests J R κ) (hk : D.g ∈ C.K) :
    H.Entries (fun p => (J p).normalize (R p)) κ := by
  have ha : (a₀).rep ∈ C.K := C.K.one_mem
  have hl : (l₀).rep ∈ C.K := C.K.mul_mem C.K.one_mem ha
  have hs : (s₀).rep ∈ C.K := H.top_rep.symm ▸ hk
  have hr : (l₁).rep ∈ C.K := C.K.mul_mem (H.right_rep.symm ▸ C.K.one_mem) hs
  exact ⟨H.sixMeasures.reorder.first J R 1 T.a,
    H.sixMeasures.long.later (a₀) ha (π := H.sourceRep) H.firstAct J R 1 T.b,
    H.sixMeasures.bottom.later (l₀) hl (π := H.sourceRep) H.leftAct J R κ T.c,
    H.sixMeasures.sorted.first J R κ T.s,
    H.sixMeasures.reorder'.later (s₀) hs (π := H.sourceRep) H.acrossAct J R 1 T.a',
    H.sixMeasures.long'.later (l₁) hr (π := H.sourceRep) H.rightAct J R 1 T.b'⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
