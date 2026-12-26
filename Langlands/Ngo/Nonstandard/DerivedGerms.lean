import Langlands.Ngo.Nonstandard.CapDerived
import Langlands.Ngo.Nonstandard.CapTensor
import Langlands.Ngo.Support.StrictLocalCap

/-! # Degree-lowering operators of a derived cap action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {H A H' A' : Db ℓ X}

/-- The ordinary cohomology pairing of a derived action, with the acting class
in degree minus one. -/
def capCohomology (c : H ⊗ A ⟶ A) (m : ℤ) :
    (ordinary ℓ X (-1)).obj H ⊗ (ordinary ℓ X m).obj A ⟶
      (ordinary ℓ X (m - 1)).obj A :=
  CapDerived.product (-1) m (m - 1) (by omega) H.obj A.obj ≫
    (ordinary ℓ X (m - 1)).map c

theorem capCohomology_naturality {c : H ⊗ A ⟶ A} {d : H' ⊗ A' ⟶ A'}
    (l : H ⟶ H') (r : A ⟶ A') (h : (l ⊗ₘ r) ≫ d = c ≫ r) (m : ℤ) :
    ((ordinary ℓ X (-1)).map l ⊗ₘ (ordinary ℓ X m).map r) ≫ capCohomology d m =
      capCohomology c m ≫ (ordinary ℓ X (m - 1)).map r := by
  let F := ordinary ℓ X (m - 1)
  have e : F.map (l ⊗ₘ r) ≫ F.map d = F.map c ≫ F.map r := by
    rw [← F.map_comp, ← F.map_comp, h]
  unfold capCohomology
  rw [Category.assoc]
  exact (CapDerived.product_map_assoc (-1) m (m - 1) (by omega) l.hom r.hom (F.map d)).trans
    (congrArg (CapDerived.product (-1) m (m - 1) (by omega) H.obj A.obj ≫ ·) e)

/-- The linear cap action on the total ordinary stalk. -/
def derivedCap (c : H ⊗ A ⟶ A) (x : X) :
    (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ]
      Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x) :=
  (capSections.exists_total (A := A) (capCohomology c)).choose x

namespace derivedCap

variable (c : H ⊗ A ⟶ A)

theorem computes (x : X) : IsCapPairing.Computes A ((ordinary ℓ X (-1)).obj H)
    (fun m => capSections (capCohomology c m)) x (derivedCap c x) :=
  (capSections.exists_total (A := A) (capCohomology c)).choose_spec.1 x

theorem germs (x : X) : HasLinearCapsOnGerms x A (derivedCap c x) :=
  (computes c x).germs

theorem specializes {s t : X} {f : residueProEtalePoint X s ⟶ residueProEtalePoint X t}
    {α : fiber ℓ X t ⟶ fiber ℓ X s} (h : TransportsGeometricGerms ℓ X s t f α)
    (v : (fiber ℓ X t).obj ((ordinary ℓ X (-1)).obj H)) (w : stalkTotal ℓ A t) :
    capSections.specialize A α (derivedCap c t v w) =
      derivedCap c s (α.app _ v) (capSections.specialize A α w) :=
  capSections.specialize_apply h (computes c t) (computes c s) v w

omit [TopologicalSpace.NoetherianSpace X] in
private theorem map_germ (x : X) {M N : Modules ℓ X} (g : M ⟶ N)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U) (p : M.X.obj.obj (op U)) :
    (fiber ℓ X x).map g (condensedQbarGerm ℓ X x M U a p) =
      condensedQbarGerm ℓ X x N U a (g.hom.hom.app (op U) p) := by
  let t := geometricPoint X x
  have h₁ := congrArg (fun f => f.hom.app (op U))
    ((upperStarLowerStarAdjunction Ab.{u + 1} t).unit.naturality g.hom)
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h₁
  have h₂ := ((upperStar Ab.{u + 1} t).map g.hom).hom.naturality
    (geometricProEtaleSection t U a.down).op
  suffices e : condensedQbarGerm ℓ X x M U a ≫
        (forget₂ _ Ab.{u + 1}).map ((fiber ℓ X x).map g) =
      g.hom.hom.app (op U) ≫ condensedQbarGerm ℓ X x N U a from ConcreteCategory.congr_hom e p
  unfold condensedQbarGerm
  rw [reassoc_of% h₁, lowerStar_map_hom_app, Category.assoc, Category.assoc]
  erw [← (geometricFiberForgetIso ℓ X x).hom.naturality g, reassoc_of% h₂]

omit [TopologicalSpace.NoetherianSpace X] in
private theorem map_of (x : X) {B B' : Db ℓ X} (r : B ⟶ B') (m : ℤ)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
    (p : ((ordinary ℓ X m).obj B).X.obj.obj (op U)) :
    stalkTotalMap ℓ x r (DirectSum.of (stalkSpace ℓ B x) m
        (condensedQbarGerm ℓ X x ((ordinary ℓ X m).obj B) U a p)) =
      DirectSum.of (stalkSpace ℓ B' x) m
        (condensedQbarGerm ℓ X x ((ordinary ℓ X m).obj B') U a
          (((ordinary ℓ X m).map r).hom.hom.app (op U) p)) := by
  rw [stalkTotalMap, DirectSum.lmap_of]
  exact congrArg (DirectSum.of (stalkSpace ℓ B' x) m) (map_germ x ((ordinary ℓ X m).map r) U a p)

variable {c}

/-- Maps of both complexes intertwining the derived cap maps also intertwine
the resulting linear operators on total stalks. -/
theorem naturality {d : H' ⊗ A' ⟶ A'} (l : H ⟶ H') (r : A ⟶ A')
    (h : (l ⊗ₘ r) ≫ d = c ≫ r) (x : X)
    (v : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H)) (w : stalkTotal ℓ A x) :
    stalkTotalMap ℓ x r (derivedCap c x v w) =
      derivedCap d x ((fiber ℓ X x).map ((ordinary ℓ X (-1)).map l) v) (stalkTotalMap ℓ x r w) := by
  induction w using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => rw [map_add, map_add, hw, hz, map_add, map_add]
  | of m w =>
    obtain ⟨U, a, p, q, rfl, rfl⟩ :=
      exists_common_germs x ((ordinary ℓ X (-1)).obj H) ((ordinary ℓ X m).obj A) v w
    have e := capSections.naturality ((ordinary ℓ X (-1)).map l) ((ordinary ℓ X m).map r)
      ((ordinary ℓ X (m - 1)).map r) (capCohomology_naturality l r h m)
    rw [computes c x m U a p q, map_of, map_of, map_germ, computes d x m U a]
    exact congrArg (DirectSum.of (stalkSpace ℓ A' x) (m - 1))
      (congrArg (fun z => condensedQbarGerm ℓ X x ((ordinary ℓ X (m - 1)).obj A') U a z)
        (ConcreteCategory.congr_hom (NatTrans.congr_app e.symm (op U)) (p ⊗ₜ[ℤ] q)))

end derivedCap
end Langlands.Ngo.Nonstandard
