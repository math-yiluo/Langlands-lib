import Langlands.Endoscopy.Weighted.CurveFrameFrobenius
import Langlands.Endoscopy.Weighted.CyclicDiscLoops

/-! # From sections on geometric family discs to loops over the residue tensor -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Endoscopy.Weighted.CurveFrame
open FrameDiagram
section Compare
variable {B Y Z : Scheme.{u}} (b : Y ⟶ B) (c : Z ⟶ B) (H : GroupScheme B)
  {U : Over Y} {V : Over Z} (e : (Over.map c).obj V ≅ (Over.map b).obj U)

/-- Compare sections over two bases by their common source over the original base. -/
def compareSections : (U ⟶ ((baseChange b).obj H).X) ≃* (V ⟶ ((baseChange c).obj H).X) :=
  (baseChangePointsEquiv b H U).trans <| MulEquiv.trans
    { toFun := fun a => e.hom ≫ a
      invFun := fun a => e.inv ≫ a
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_mul' := fun a d => MonObj.comp_mul _ a d }
    (baseChangePointsEquiv c H V).symm

theorem compareSections_down (a : U ⟶ ((baseChange b).obj H).X) :
    baseChangePointsEquiv c H V (compareSections b c H e a) = e.hom ≫ baseChangePointsEquiv b H U a :=
  MulEquiv.apply_symm_apply _ _

theorem compareSections_change {T : Over B} {f : T ⟶ T} {D : Over T.left}
    (j : (Over.map c).obj V ≅ (Over.map T.hom).obj D)
    (g : (Over.map f.left).obj D ⟶ D) (v : V ⟶ V)
    (h : j.hom ≫ Change.down g = (Over.map c).map v ≫ j.hom)
    (a : D ⟶ ((baseChange T.hom).obj H).X) :
    compareSections T.hom c H j (Change.scalar H g a) = v ≫ compareSections T.hom c H j a := by
  apply (baseChangePointsEquiv c H V).injective
  rw [compareSections_down,Change.scalar_down,baseChangePointsEquiv_naturality,
    compareSections_down,← Category.assoc,h,Category.assoc]

end Compare

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  (δ : ∀ x : Places X, Coordinate X x.val) (x : Places X) (H : GroupScheme X.left)

local notation "A₀" => atPoint X x.val (coeffs k)
local notation "b₀" => Over.hom (family X (GeometricPicard.test k))
abbrev coordMap : Spec (.of (PowerSeries (X.left.residueField x.val))) ⟶ X.left :=
  (δ x).disc.toCurve
local notation "c₀" => coordMap X δ x
local notation "H₀" => familyGroup X H (GeometricPicard.test k)

/-- Pull the original group back along the formal coordinate. -/
abbrev discGroup := (baseChange c₀).obj H

/-- Both disc maps induce the same morphism to the original curve. -/
def discIso : (Over.map c₀).obj (Loop.discSpec A₀) ≅ (Over.map b₀).obj (disc X δ x) :=
  Over.isoMk (Iso.refl _) (by
    let := scalars X x.val
    rw [Iso.refl_hom,Category.id_comp]
    exact toFamily_snd (K := X.left.residueField x.val) (coeffs k) (δ x).disc)

/-- The same identification after removing the centre. -/
def punctIso : (Over.map c₀).obj (Loop.puncturedSpec A₀) ≅ (Over.map b₀).obj (punct X δ x) :=
  Over.isoMk (Iso.refl _) (by
    let := scalars X x.val
    change 𝟙 _ ≫ ((Loop.puncture A₀).left ≫ discMap X x.val (coeffs k) (δ x)) ≫ b₀ =
      (Loop.puncturedSpec A₀).hom ≫ c₀
    rw [Category.id_comp,Category.assoc]
    change (Loop.puncture A₀).left ≫ toFamily (K := X.left.residueField x.val) (coeffs k)
      (δ x).disc ≫ (family X (test (coeffs k))).hom = _
    rw [toFamily_snd,← Category.assoc]
    exact congrArg (· ≫ c₀) (Over.w (Loop.puncture A₀)))

/-- Disc sections in positive loop coordinates. -/
def positive : (disc X δ x ⟶ (H₀).X) ≃* (Loop.positive (discGroup X δ x H)).obj A₀ :=
  compareSections b₀ c₀ H (discIso X δ x)

/-- Puncture sections in loop coordinates. -/
def loops : (punct X δ x ⟶ (H₀).X) ≃* (Loop.loop (discGroup X δ x H)).obj A₀ :=
  compareSections b₀ c₀ H (punctIso X δ x)

theorem loops_down (a : punct X δ x ⟶ (H₀).X) :
    baseChangePointsEquiv c₀ H (Loop.puncturedSpec A₀) (loops X δ x H a) =
      (punctIso X δ x).hom ≫ baseChangePointsEquiv b₀ H (punct X δ x) a :=
  compareSections_down _ _ _ _ _

theorem loops_restrict (d : disc X δ x ⟶ (H₀).X) :
    loops X δ x H (incl X δ x ≫ d) =
      (Loop.inclusion (discGroup X δ x H)).app A₀ (positive X δ x H d) := by
  apply (baseChangePointsEquiv c₀ H (Loop.puncturedSpec A₀)).injective
  change _ = baseChangePointsEquiv c₀ H _ (Loop.puncture A₀ ≫ positive X δ x H d)
  erw [loops_down,baseChangePointsEquiv_naturality,baseChangePointsEquiv_naturality,
    positive,compareSections_down,← Category.assoc,← Category.assoc]

theorem loops_integral (a : punct X δ x ⟶ (H₀).X) :
    loops X δ x H a ∈ Loop.integral (discGroup X δ x H) A₀ ↔
      ∃ d : disc X δ x ⟶ (H₀).X, incl X δ x ≫ d = a := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨(positive X δ x H).symm p,(loops X δ x H).injective ?_⟩
    rw [loops_restrict,MulEquiv.apply_symm_apply]
    exact hp
  · rintro ⟨d,rfl⟩
    exact ⟨_,(loops_restrict X δ x H d).symm⟩

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [IsIntegral (geom X)] [NoetherianSpace (geom X)]

theorem loops_change (τ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (a : punct X δ x ⟶ (H₀).X) :
    loops X δ x H (Change.scalar H ((change X τ δ).puncture x) a) =
      (Loop.loop (discGroup X δ x H)).map (atPointMap X (CommAlgCat.isoMk τ).hom x.val)
        (loops X δ x H a) := by
  let g := atPointMap X (CommAlgCat.isoMk τ).hom x.val
  refine compareSections_change c₀ H (punctIso X δ x) ((change X τ δ).puncture x)
    (Loop.puncturedSpecMap g) ?_ a
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (Loop.puncturedSpecMap g).left = (Loop.puncturedSpecMap g).left ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]

/-- Evaluation of a principal adele after any coefficient projection on the puncture. -/
theorem loops_rational [LocallyOfFiniteType (H₀).X.hom]
    {B : CommAlgCat.{u} (X.left.residueField x.val)} (f : A₀ ⟶ B)
    (p : generic X ⟶ (H₀).X) :
    (baseChangePointsEquiv c₀ H (Loop.puncturedSpec B)
      ((Loop.loop (discGroup X δ x H)).map f
        (loops X δ x H ((rationalAdeles X δ H₀ p).val x)))).left =
      (Loop.puncturedSpecMap f).left ≫ (branch X δ x).left ≫
        (baseChangePointsEquiv b₀ H (generic X) p).left := by
  change (baseChangePointsEquiv c₀ H (Loop.puncturedSpec B)
    (Loop.puncturedSpecMap f ≫ loops X δ x H (branch X δ x ≫ p))).left = _
  rw [baseChangePointsEquiv_naturality,loops_down,baseChangePointsEquiv_naturality,
    Over.comp_left,Over.comp_left,Over.comp_left]
  change _ ≫ 𝟙 _ ≫ _ ≫ _ = _
  rw [Category.id_comp]
  rfl

end Langlands.Endoscopy.Weighted.CurveFrame
