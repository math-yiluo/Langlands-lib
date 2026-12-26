import Langlands.Endoscopy.MW.PureFrame
import Langlands.Endoscopy.MW.KSpace

/-! # Twisted frames from pure inner charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

/-- The twisted K-space laws on a prescribed family of components and actions. -/
structure TwistedFrame {I : Type} (B : I → Component ℝ) (θ : ∀ i, (B i).G ≅ (B i).G) where
  f : Frame B
  maps : SpaceMaps f θ
  cocycle : ∀ i j, Frame.IsCocycle (B i) (f.u i j)
  enumerate : ∀ i c, Frame.IsCocycle (B i) c → FixedImage (B i) (θ i) c →
    ∃! j, Frame.SameImage (B i) c (f.u i j)

namespace TwistedFrame
variable {I : Type} {B : I → Component ℝ} {θ : ∀ i, (B i).G ≅ (B i).G} (R : TwistedFrame B θ)

private theorem refl : R.f.Equivalent R.f := by
  refine ⟨fun _ _ => 1, ?_, ?_⟩
  · intro i j T a x
    rw [MonObj.comp_one, Component.project, MonObj.one_comp, MulAut.conj_apply, one_mul,
      inv_one, mul_one]
  · intro i j σ
    rw [MonObj.comp_one, one_mul, inv_one, mul_one]

/-- Equip the family with the whole equivalence class of the given frame. -/
def toKSpace (h : Nonempty I) (hf : Finite I) : KSpace where
  family := {
    Index := I
    nonempty := h
    finite := hf
    component := B
    frames := {e | R.f.Equivalent e}
    isClass := ⟨R.f, R.refl, fun _ => Iff.rfl⟩ }
  frame := R.f
  member := R.refl
  θ := θ
  maps := R.maps
  cocycle := R.cocycle
  enumerate := R.enumerate

end TwistedFrame

namespace PureChart
variable {A : Component ℝ} {p : Cochain A}

/-- An action on the source and the image of its origin in the base chart. -/
structure Twist (C : PureChart A p) (θ : A.G ≅ A.G) where
  action : C.B.G ≅ C.B.G
  t : barSpec ℝ ⟶ A.G.X
  desc : Descends A θ p t
  intertwine : ∀ {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ C.B.G.X),
    C.e.toFun a (x ≫ action.hom.hom.hom) * (a ≫ t) =
      (a ≫ t) * (C.e.toFun a x ≫ θ.hom.hom.hom)

/-- The relative maps and cochains are determined by the charts into a common base. -/
def Realizes {I : Type} {P : I → Cochain A} {θ : A.G ≅ A.G}
    (M : ∀ i, PureChart A (P i)) (S : ∀ i, (M i).Twist θ)
    (R : TwistedFrame (fun i => (M i).B) (fun i => (S i).action)) : Prop :=
  ∀ i j, R.f.ψ i j = compare (M i).e (M j).e ∧
    R.f.ψsc i j = compare (M i).s (M j).s ∧ R.f.u i j = (M i).relative (M j) ∧
    (M i).e.toFun (𝟙 _) (R.maps.shift i j) * (S i).t = (S j).t

end PureChart

/-- The fixed-image enumeration at a single base suffices for the twisted frame. -/
def TwistedFrameStatement : Prop :=
  ∀ (A : Component ℝ) (θ : A.G ≅ A.G) (I : Type) (P : I → Cochain A),
    (∀ i, Frame.IsCocycle A (P i)) →
    (∀ c, Frame.IsCocycle A c → FixedImage A θ c → ∃! j, Frame.SameImage A c (P j)) →
    ∀ (M : ∀ i, PureChart A (P i)) (S : ∀ i, (M i).Twist θ),
      ∃ R, PureChart.Realizes M S R

end Langlands.Endoscopy.MW
