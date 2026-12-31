import Langlands.Endoscopy.Weighted.CurveFrameLoops

/-! # Restriction of the geometric family disc to a coefficient projection -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted.CurveFrame
variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  (δ : ∀ x : Places X, Coordinate X x.val) (x : Places X)
  {B : CommAlgCat.{u} (X.left.residueField x.val)} (f : atPoint X x.val (coeffs k) ⟶ B)
  (H : GroupScheme X.left)

local notation "b₀" => Over.hom (family X (GeometricPicard.test k))
local notation "c₀" => coordMap X δ x
local notation "H₀" => familyGroup X H (GeometricPicard.test k)
local notation "G₀" => discGroup X δ x H

/-- The component over the geometric curve obtained from a map of coefficient algebras. -/
abbrev projectedDisc : Over (geom X) :=
  Over.mk ((Loop.discSpecMap f).left ≫ (disc X δ x).hom)

abbrev projectedPuncture : Over (geom X) :=
  Over.mk ((Loop.puncturedSpecMap f).left ≫ (punct X δ x).hom)

local notation "D₀" => projectedDisc X δ x f
local notation "U₀" => projectedPuncture X δ x f

def projectDisc : D₀ ⟶ disc X δ x := Over.homMk (Loop.discSpecMap f).left rfl

def projectPuncture : U₀ ⟶ punct X δ x := Over.homMk (Loop.puncturedSpecMap f).left rfl

def projectedIncl : U₀ ⟶ D₀ := Over.homMk (Loop.puncture B).left (by
  change _ ≫ (Loop.discSpecMap f).left ≫ _ = (Loop.puncturedSpecMap f).left ≫ _ ≫ _
  rw [Loop.puncture_naturality_assoc])

private def projectedDiscIso : (Over.map c₀).obj (Loop.discSpec B) ≅ (Over.map b₀).obj D₀ :=
  Over.isoMk (Iso.refl _) (by
    rw [Iso.refl_hom,Category.id_comp]
    have h := Over.w ((Over.map c₀).map (Loop.discSpecMap f) ≫ (discIso X δ x).hom)
    change ((Loop.discSpecMap f).left ≫ 𝟙 _) ≫ (disc X δ x).hom ≫ b₀ = _ at h
    rw [Category.comp_id, ← Category.assoc] at h
    exact h)

private def projectedPunctureIso : (Over.map c₀).obj (Loop.puncturedSpec B) ≅ (Over.map b₀).obj U₀ :=
  Over.isoMk (Iso.refl _) (by
    rw [Iso.refl_hom,Category.id_comp]
    have h := Over.w ((Over.map c₀).map (Loop.puncturedSpecMap f) ≫ (punctIso X δ x).hom)
    change ((Loop.puncturedSpecMap f).left ≫ 𝟙 _) ≫ (punct X δ x).hom ≫ b₀ = _ at h
    rw [Category.comp_id, ← Category.assoc] at h
    exact h)

/-- Positive loops over the target coefficients as sections on the projected disc. -/
def projectedPositive : (D₀ ⟶ (H₀).X) ≃* (Loop.positive G₀).obj B :=
  compareSections b₀ c₀ H (projectedDiscIso X δ x f)

/-- Loops over the target coefficients as sections on the projected puncture. -/
def projectedLoops : (U₀ ⟶ (H₀).X) ≃* (Loop.loop G₀).obj B :=
  compareSections b₀ c₀ H (projectedPunctureIso X δ x f)

theorem projectedLoops_restrict (d : D₀ ⟶ (H₀).X) :
    projectedLoops X δ x f H (projectedIncl X δ x f ≫ d) =
      (Loop.inclusion G₀).app B (projectedPositive X δ x f H d) := by
  apply (baseChangePointsEquiv c₀ H (Loop.puncturedSpec B)).injective
  change _ = baseChangePointsEquiv c₀ H _ (Loop.puncture B ≫ projectedPositive X δ x f H d)
  erw [projectedLoops,compareSections_down,baseChangePointsEquiv_naturality,
    baseChangePointsEquiv_naturality,projectedPositive,compareSections_down,
    ← Category.assoc,← Category.assoc]

theorem projectedLoops_integral (a : U₀ ⟶ (H₀).X) :
    projectedLoops X δ x f H a ∈ Loop.integral G₀ B ↔
      ∃ d : D₀ ⟶ (H₀).X, projectedIncl X δ x f ≫ d = a := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨(projectedPositive X δ x f H).symm p,(projectedLoops X δ x f H).injective ?_⟩
    rw [projectedLoops_restrict,MulEquiv.apply_symm_apply]
    exact hp
  · rintro ⟨d,rfl⟩
    exact ⟨_,(projectedLoops_restrict X δ x f H d).symm⟩

theorem projectedLoops_project (a : punct X δ x ⟶ (H₀).X) :
    projectedLoops X δ x f H (projectPuncture X δ x f ≫ a) =
      (Loop.loop G₀).map f (loops X δ x H a) := by
  apply (baseChangePointsEquiv c₀ H (Loop.puncturedSpec B)).injective
  change _ = baseChangePointsEquiv c₀ H _ (Loop.puncturedSpecMap f ≫ loops X δ x H a)
  refine (compareSections_down b₀ c₀ H (projectedPunctureIso X δ x f)
    (projectPuncture X δ x f ≫ a)).trans ?_
  rw [baseChangePointsEquiv_naturality, baseChangePointsEquiv_naturality,
    loops_down, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ _)
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (Loop.puncturedSpecMap f).left = (Loop.puncturedSpecMap f).left ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [IsIntegral (geom X)] [NoetherianSpace (geom X)]

def projectedBranch : U₀ ⟶ generic X := projectPuncture X δ x f ≫ branch X δ x

theorem projectedLoops_rational [LocallyOfFiniteType (H₀).X.hom]
    (p : generic X ⟶ (H₀).X) :
    projectedLoops X δ x f H (projectedBranch X δ x f ≫ p) =
      (Loop.loop G₀).map f (loops X δ x H ((rationalAdeles X δ H₀ p).val x)) := by
  rw [projectedBranch, Category.assoc, projectedLoops_project]
  rfl

end Langlands.Endoscopy.Weighted.CurveFrame
