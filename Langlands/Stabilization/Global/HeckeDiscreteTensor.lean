import Langlands.Stabilization.Global.HeckeSphericalCopy
import Langlands.Stabilization.Global.HeckeWeights

/-! # Local factor data for the ordinary discrete expansion -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

universe u i w d a₁ b₁ c₁ y k z

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a}
  {E : PositiveExpansion.{w,i,0,k,z} A} (K : Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)

/-- The displayed elements in the local groups of a label, inserted into
its global group using the inverse coordinate maps. -/
def insertLabel (C : ∀ e, K.CompactCoordinates e) (l : K.active)
    (h : ∀ v, (K.system v).H ((K.P v).coord (K.label l v))) :
    AdelicGroupPoints F (A.group (E.coord l.val)) :=
  finiteSetInsertion F _ K.S fun v => ((C (K.activeDatum l)).point v).symm
    (cast (congrArg (K.system v).H (K.coordinate l v)) (h v))

/-- Topological coordinates and one test of Haar normalization per datum,
followed by the occurrence of the displayed unitary factors for each label. -/
structure LocalProducts (C : ∀ e, K.CompactCoordinates e) : Prop where
  hausdorff : ∀ e v, T2Space ((K.system v).H (K.loc v e))
  compact : ∀ e v, LocallyCompactSpace ((K.system v).H (K.loc v e))
  countable : ∀ e v, SecondCountableTopology ((K.system v).H (K.loc v e))
  forward : ∀ e v, Continuous ((C e).point v)
  backward : ∀ e v, Continuous ((C e).point v).symm
  calibrated : ∀ e : K.U, (E.volume e.val).Calibrated
    (fun v => (K.system v).volume (K.loc v e))
    ((A.H e.val).outsideValue (K.B.target e).K (finitePlacesIn K.S))
    (fun x v => (C e).point v (atPlace F _ v.val x)) (∏ v, (C e).scale v)
  unitary : ∀ l : K.active, ∀ v, ((K.P v).rep (K.label l v)).PreservesInner
  occurs : ∀ l : K.active, (E.rep l.val).OccursAt (fun v => (K.P v).rep (K.label l v))
    (K.B.target (K.activeDatum l)).outsideUnits (K.insertLabel C l)

/-- The action of the complementary Hecke algebra on the global models. -/
structure SphericalSupport : Prop where
  central : ∀ e, (K.B.target e).CentralUnits
  trivial : ∀ l : K.active, (A.H (E.coord l.val)).X = ⊥
  unitary : ∀ l : K.active, (E.rep l.val).PreservesInner
  spherical : ∀ l : K.active, ∃ c, HasSphericalCharacter (E.rep l.val).algebraic
    (K.B.target (K.activeDatum l)).unitSubgroup (awayKernel F _ K.S) c ⊤
  support : ∀ l, ∀ h : E.coord l ∈ K.U, (∃ x, x ≠ 0 ∧
    (E.rep l).Fixed (K.B.target ⟨_, h⟩).outsideUnits x) → l ∈ K.active

end FamilySystem.PositiveExpansion.Localization

namespace HeckeSystem.SimpleFamily

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
  {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (t : ℝ) (c : Z.U.CA Z.D)
  (M : J.Models t c)
  (T : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,i,0} (J.expansion t c M))

/-- Selection at this level in the canonical ordinary isotypic spaces. -/
structure VisibleLabels : Prop where
  cover : ∀ e : J.simple, (J.stage e).D.Covers (B.M e.val).T.transfer.val t c
  other : ∀ e : T.U, e.val ∉ J.simple → (T.B.target e).CentralUnits
  good : ∀ e : T.U, e.val ∈ J.simple → (B.Y e.val).V ⊆ finitePlacesIn T.S
  level : ∀ e : T.U, e.val ∈ J.simple → ∀ v ∉ finitePlacesIn T.S,
    (T.B.target e).K v = (B.Y e.val).U.K v
  labels : ∀ l : J.Index t c, l.1.val ∈ T.U →
    (l ∈ T.active ↔ (J.stage l.1).D.Visible (finitePlacesIn T.S) l.2.val)

end HeckeSystem.SimpleFamily

/-- The spherical support criterion produces normalized tensor models.
For the actual ordinary expansion it follows from isotypic visibility. -/
def HeckeDiscreteTensorStatement : Prop :=
  HeckeOutsideHaarStatement → HeckeSphericalTensorStatement.{z,c₁} →
  HeckePureTensorsStatement.{z,c₁} → HeckeSphericalCopyStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n},
  (∀ {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a} {E : FamilySystem.PositiveExpansion.{w,i,0,k,z} A}
    (T : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)
    (C : ∀ e, T.CompactCoordinates e), T.LocalProducts C → T.SphericalSupport →
      ∃ R : T.TensorModel, R.C = C) ∧
  ∀ {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (t : ℝ) (c : Z.U.CA Z.D) (M : J.Models t c)
    (T : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,i,0} (J.expansion t c M)),
    J.VisibleLabels t c M T → T.SphericalSupport

end Langlands.Stabilization.Global
