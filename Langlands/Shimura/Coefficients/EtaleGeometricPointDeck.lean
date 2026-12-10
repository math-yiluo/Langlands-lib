import Langlands.Shimura.Coefficients.Etale
import Langlands.CategoryTheory.EquivariantDiagram
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.FiniteEtale
import Mathlib.CategoryTheory.CofilteredSystem

/-! # Compatible lifts and deck elements over a geometric point -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry CategoryTheory

universe u v w

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {I : Type v} [Category.{w} I] {D : I ⥤ GrpCat.{u}}
  (Y : EquivariantDiagram D X.Etale) (hY : ∀ i, IsFiniteGeometricTorsor X (Y.action i))

local notation "Z" => Spec (CommRingCat.of Ω)

/-- The geometric fibres of the cover diagram above the point `p`. -/
abbrev etalePointLiftDiagram (p : Z ⟶ X) : I ⥤ Type u :=
  Y.obj ⋙ (Scheme.pointSmallEtale p).fiber

include hY in
/-- Every geometric point has a compatible family of lifts to a cofiltered
diagram of finite geometric torsors. -/
theorem exists_compatible_etalePointLifts [IsCofilteredOrEmpty I] (p : Z ⟶ X) :
    ∃ (l : ∀ i, Z ⟶ (Y.action i).V.left),
      (∀ i, l i ≫ (Y.action i).V.hom = p) ∧
      ∀ {i j : I} (f : i ⟶ j), l i ≫ (Y.obj.map f).left = l j := by
  let F := etalePointLiftDiagram Y p
  have (i : I) : Finite (F.obj i) :=
    Scheme.FiniteEtale.finite_fiber p ⟨(Y.action i).V, (hY i).2.1⟩
  have (i : I) : Nonempty (F.obj i) := by
    let V := (Y.action i).V
    have : IsFinite V.hom := (hY i).2.1
    obtain ⟨l, hl⟩ := V.hom.exists_lift_of_isSepClosed p
      ⟨IsLocalRing.closedPoint Ω, (hY i).2.2.1 _⟩
    exact ⟨Over.homMk l hl⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system F
  refine ⟨fun i => (s i).left, fun i => Over.w (s i), fun f => ?_⟩
  exact congrArg CommaMorphism.left (hs f)

include hY in
/-- The unique stagewise deck elements returning the lifts precomposed by `g`
to the original lifts commute with the group transitions. -/
theorem exists_compatible_etalePointDeckElements (p : Z ⟶ X)
    (l : ∀ i, Z ⟶ (Y.action i).V.left) (hl : ∀ i, l i ≫ (Y.action i).V.hom = p)
    (hCompat : ∀ {i j : I} (f : i ⟶ j), l i ≫ (Y.obj.map f).left = l j)
    (g : Z ⟶ Z) (hg : g ≫ p = p) :
    ∃ (a : ∀ i, D.obj i),
      (∀ i, g ≫ l i ≫ ((Y.action i).ρ (a i)).asHom.left = l i) ∧
      ∀ {i j : I} (f : i ⟶ j), (D.map f).hom (a i) = a j := by
  have h (i : I) : ∃! a : D.obj i,
      (g ≫ l i) ≫ ((Y.action i).ρ a).asHom.left = l i :=
    (hY i).2.2.2 Ω (g ≫ l i) (l i) (by rw [Category.assoc, hl i, hg])
  let a (i : I) : D.obj i := (h i).choose
  have ha (i : I) :
      (g ≫ l i) ≫ ((Y.action i).ρ (a i)).asHom.left = l i :=
    (h i).choose_spec.1
  refine ⟨a, fun i => (Category.assoc _ _ _).symm.trans (ha i), ?_⟩
  intro i j f
  apply (h j).choose_spec.2
  have hcomm :
      ((Y.action i).ρ (a i)).asHom.left ≫ (Y.obj.map f).left =
        (Y.obj.map f).left ≫ ((Y.action j).ρ ((D.map f).hom (a i))).asHom.left :=
    congrArg (fun k : (Y.action i).V ⟶ (Y.action j).V => k.left) (Y.comm f (a i))
  calc
    (g ≫ l j) ≫ ((Y.action j).ρ ((D.map f).hom (a i))).asHom.left =
        ((g ≫ l i) ≫ ((Y.action i).ρ (a i)).asHom.left) ≫ (Y.obj.map f).left := by
      rw [← hCompat f]
      simp only [Category.assoc, hcomm]
    _ = l j := by rw [ha i, hCompat f]

end Langlands.Shimura.Coefficients
