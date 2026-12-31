import Langlands.Endoscopy.Rigid.Global.AdjointComparison
import Langlands.Endoscopy.Rigid.Global.EndoscopicCenter

/-! # The coordinates of a matched quotient torus on the simply connected cover -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data
open Stabilization.Elliptic Stabilization.Geometric DualTorusLift PlusDescent
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {B : CoverDiagram G} {a : CompatibleChoices B.p} {H : Component F} {b : Choice F H.G}
  {e : b.lattice (AlgebraicClosure F) ≃ₗ[ℤ] a.source.lattice (AlgebraicClosure F)}
  (Z : EndoscopicCenter B a H b e) (s : Choice F G)

local notation "K" => AlgebraicClosure F
local notation "T" => B.scTori s
local notation "U" => B.groupTorusPair s
local notation "V" => Z.choices.torusPair Z.valid

/-- A torus isomorphism and its quotient, oriented from the original group
into the endoscopic group. The composite with the fixed lattice comparison
is induced by geometric conjugation in the original group. -/
structure TorusMatch where
  u : s.torus ≅ b.torus
  ubar : (U).Sbar ≅ (V).Sbar
  comm : (U).q ≫ ubar.hom = u.hom ≫ (V).q
  geometric : IsGeometricComparison (B.withCover s) a.source
    (e.toLinearMap.comp (latticeMap («K» := K) u.hom))

namespace TorusMatch

variable {Z s} (w : TorusMatch Z s)

/-- Coordinates on the adjoint torus and the free part of the fundamental group. -/
def coordinates : (T).target.lattice K →ₗ[ℤ] a.target.lattice K × FreePart (a.source.corootImage K) :=
  Z.extend.comp ((latticeMap w.ubar.hom).comp (latticeMap (B.quotientTorusMap s)))

theorem coordinates_map (x : (T).source.lattice K) :
    w.coordinates (latticeMap (T).torusMap x) =
      (a.adjointLattice (e (latticeMap w.u.hom ((B.withCover s).corootMap K x))), 0) := by
  have he : (T).torusMap ≫ B.quotientTorusMap s ≫ w.ubar.hom =
      (B.withCover s).scToTorus ≫ w.u.hom ≫ Z.choices.torusMap := by
    erw [← Category.assoc, B.quotientTorusMap_comp s, Category.assoc, w.comm]
    rfl
  change Z.extend (latticeMap w.ubar.hom (latticeMap (B.quotientTorusMap s)
    (latticeMap (T).torusMap x))) = _
  erw [← latticeMap_comp_apply,
    ← latticeMap_comp_apply, he, latticeMap_comp_apply, latticeMap_comp_apply,
    Z.extend_map]
  have hx : (B.withCover s).corootMap K x ∈ (B.withCover s).corootImage K := ⟨x, rfl⟩
  exact Prod.ext rfl (freeProjection_zero _ (w.geometric.mem_corootImage hx))

/-- Agreement on the covering torus determines the entire map into the
product of the two torsion-free lattices. -/
theorem exists_comparison :
    ∃ n : (T).target.lattice K →ₗ[ℤ] a.target.lattice K,
      IsGeometricComparison (T).target a.target n ∧ ∀ x, w.coordinates x = (n x, 0) := by
  obtain ⟨n, hn, hc⟩ := B.exists_adjointComparison s a _ w.geometric
  refine ⟨n, hn, fun x => ?_⟩
  have : Module.IsTorsionFree ℤ (a.target.lattice K) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice K
      (IsTorus.baseChange («K» := K) a.target.isMaximal.1)
  obtain ⟨d, hd, hl⟩ := (T).lattice_multiple (B.scPair_valid K)
  obtain ⟨y, hy⟩ := hl x
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply smul_right_injective (a.target.lattice K × FreePart (a.source.corootImage K)) hd'
  change (d : ℤ) • w.coordinates x = ((d : ℤ) • n x, (d : ℤ) • (0 : FreePart (a.source.corootImage K)))
  rw [← map_smul, smul_zero, ← map_smul, ← hy, w.coordinates_map, hc]
  rfl

/-- The projection needed to evaluate a central correction is preserved
on every cocharacter, before passing to any multiples. -/
theorem coordinates_project (x : (T).target.lattice K) :
    project K (B.scPair_valid K).reductive_bar (T).target x =
      project K (B.scPair_valid K).reductive_bar a.target (w.coordinates x).1 ∧
    (w.coordinates x).2 = 0 := by
  obtain ⟨n, hn, he⟩ := w.exists_comparison
  rw [he]
  exact ⟨hn.project_eq _ x, rfl⟩

end TorusMatch

end Langlands.Endoscopy.Rigid.Global
