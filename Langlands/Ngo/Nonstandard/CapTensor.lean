import Langlands.Ngo.Nonstandard.CapSections
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.CompMonoidal

/-! # From the relative tensor product to bilinear operations on germs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory BraidedCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}
    {T M N : Modules ℓ X}

/-- Apply a relative tensor product map to a pair of sections. -/
def capSections (f : T ⊗ M ⟶ N) : T.X.obj ⊗ M.X.obj ⟶ N.X.obj :=
  let F := sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u + 1}
  Functor.LaxMonoidal.μ F T.X M.X ≫ F.map (Mod.tensorObjπ T M ≫ f.hom)

namespace capSections

/-- A commuting square of module pairings acts on sections. -/
theorem naturality {T' M' N' : Modules ℓ X}
    {f : T ⊗ M ⟶ N} {f' : T' ⊗ M' ⟶ N'} (p : T ⟶ T') (q : M ⟶ M') (r : N ⟶ N')
    (h : (p ⊗ₘ q) ≫ f' = f ≫ r) :
    (p.hom.hom ⊗ₘ q.hom.hom) ≫ capSections f' = capSections f ≫ r.hom.hom := by
  let F := sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u + 1}
  have hs : (p.hom ⊗ₘ q.hom) ≫ Mod.tensorObjπ T' M' ≫ f'.hom =
      (Mod.tensorObjπ T M ≫ f.hom) ≫ r.hom := by
    rw [← Mod.tensorObjπ_tensorHom_hom_assoc, Category.assoc,
      ← Mod.comp_hom', ← Mod.comp_hom', h]
  change (F.map p.hom ⊗ₘ F.map q.hom) ≫ Functor.LaxMonoidal.μ F T'.X M'.X ≫
      F.map (Mod.tensorObjπ T' M' ≫ f'.hom) =
    (Functor.LaxMonoidal.μ F T.X M.X ≫ F.map (Mod.tensorObjπ T M ≫ f.hom)) ≫ F.map r.hom
  rw [Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← F.map_comp, ← F.map_comp, hs]

private theorem left (c : PadicAlgCl.finiteIntermediateFieldValued ℓ X) (T M : Modules ℓ X) :
    (coefficientFunctionAction ℓ X c).app (T ⊗ M) =
      (coefficientFunctionAction ℓ X c).app T ▷ M := by
  let a := coefficientFunctionAction ℓ X c
  apply (cancel_mono (β_ T M).hom).mp
  have h : a.app (M ⊗ T) = M ◁ a.app T := Mod.smulNatTrans_app_tensor _ _ _
  exact (a.naturality (β_ T M).hom).symm.trans (by
    rw [h]
    exact (braiding_naturality_left (a.app T) M).symm)

private theorem onLeft (f : T ⊗ M ⟶ N) (c : PadicAlgCl.finiteIntermediateFieldValued ℓ X) :
    ((coefficientFunctionAction ℓ X c).app T).hom.hom ▷ M.X.obj ≫ capSections f =
      capSections f ≫ ((coefficientFunctionAction ℓ X c).app N).hom.hom := by
  let a := coefficientFunctionAction ℓ X c
  have h : (a.app T ⊗ₘ 𝟙 M) ≫ f = f ≫ a.app N := by
    rw [tensorHom_id]
    rw [← left c T M]
    exact (a.naturality f).symm
  rw [← tensorHom_id]
  exact naturality (a.app T) (𝟙 M) (a.app N) h

private theorem onRight (f : T ⊗ M ⟶ N) (c : PadicAlgCl.finiteIntermediateFieldValued ℓ X) :
    T.X.obj ◁ ((coefficientFunctionAction ℓ X c).app M).hom.hom ≫ capSections f =
      capSections f ≫ ((coefficientFunctionAction ℓ X c).app N).hom.hom := by
  let a := coefficientFunctionAction ℓ X c
  have h : (𝟙 T ⊗ₘ a.app M) ≫ f = f ≫ a.app N := by
    have ha : a.app (T ⊗ M) = T ◁ a.app M := Mod.smulNatTrans_app_tensor _ _ _
    rw [id_tensorHom, ← ha]
    exact (a.naturality f).symm
  rw [← id_tensorHom]
  exact naturality (𝟙 T) (a.app M) (a.app N) h

/-- Linearity in the two inputs follows from the module tensor product. -/
theorem pairing (f : T ⊗ M ⟶ N) : IsCapPairing T M N (capSections f) := by
  intro c U v w
  exact ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (onLeft f c) (op U)) (v ⊗ₜ[ℤ] w),
    ConcreteCategory.congr_hom (NatTrans.congr_app (onRight f c) (op U)) (v ⊗ₜ[ℤ] w)⟩

variable [TopologicalSpace.NoetherianSpace X]
    {A : Db ℓ X} {s t : X}

/-- The action of a specialization of fibre functors on all ordinary degrees. -/
def specialize (A : Db ℓ X) (α : fiber ℓ X t ⟶ fiber ℓ X s) :
    stalkTotal ℓ A t →ₗ[PadicAlgCl ℓ] stalkTotal ℓ A s :=
  DirectSum.lmap fun m => (α.app ((ordinary ℓ X m).obj A)).hom

/-- Specialization is compatible with any fixed family of pairings on sections. -/
theorem specialize_apply {f : residueProEtalePoint X s ⟶ residueProEtalePoint X t}
    {α : fiber ℓ X t ⟶ fiber ℓ X s} (hα : TransportsGeometricGerms ℓ X s t f α)
    {pair : ∀ m : ℤ, T.X.obj ⊗ ((ordinary ℓ X m).obj A).X.obj ⟶
      ((ordinary ℓ X (m - 1)).obj A).X.obj}
    {D : (fiber ℓ X t).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A t)}
    {E : (fiber ℓ X s).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A s)}
    (ht : IsCapPairing.Computes A T pair t D) (hs : IsCapPairing.Computes A T pair s E)
    (v : (fiber ℓ X t).obj T) (w : stalkTotal ℓ A t) :
    specialize A α (D v w) = E (α.app T v) (specialize A α w) := by
  induction w using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => rw [map_add, map_add, hw, hz, map_add, map_add]
  | of m w =>
    obtain ⟨U, a, p, q, rfl, rfl⟩ := exists_common_germs t T ((ordinary ℓ X m).obj A) v w
    have hg (i : ℤ) (z : ((ordinary ℓ X i).obj A).X.obj.obj (op U)) :
        specialize A α (DirectSum.of (stalkSpace ℓ A t) i
          (condensedQbarGerm ℓ X t ((ordinary ℓ X i).obj A) U a z)) =
        DirectSum.of (stalkSpace ℓ A s) i
          (condensedQbarGerm ℓ X s ((ordinary ℓ X i).obj A) U (f.hom.app U a) z) := by
      rw [specialize, DirectSum.lmap_of]
      exact congrArg (DirectSum.of (stalkSpace ℓ A s) i) (ConcreteCategory.congr_hom (hα _ U a) z)
    have hv : α.app T (condensedQbarGerm ℓ X t T U a p) =
        condensedQbarGerm ℓ X s T U (f.hom.app U a) p :=
      ConcreteCategory.congr_hom (hα T U a) p
    rw [ht m U a p q, hg, hv, hg, hs m U (f.hom.app U a) p q]

/-- Module pairings produce total operators at every point, with a single
family of section formulas and therefore compatible with specialization. -/
theorem exists_total (pair : ∀ m : ℤ, T ⊗ (ordinary ℓ X m).obj A ⟶
      (ordinary ℓ X (m - 1)).obj A) :
    ∃ D : ∀ x : X, (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ]
        Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x),
      (∀ x, IsCapPairing.Computes A T (fun m => capSections (pair m)) x (D x)) ∧
      ∀ (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
        (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α →
        ∀ v w, specialize A α (D t v w) = D s (α.app T v) (specialize A α w) := by
  choose D hD using fun x => (IsCapPairing.exists_unique_total
    (A := A) (T := T) (fun m => pairing (pair m)) x).exists
  exact ⟨D, hD, fun s t _ _ hα => specialize_apply hα (hD t) (hD s)⟩

end capSections
end Langlands.Ngo.Nonstandard
