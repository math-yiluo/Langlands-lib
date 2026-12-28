import Langlands.Ngo.Nonstandard.ColumnPull

/-! # Local cap morphisms on successive support columns -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal capPullMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] {x : X} {y : Y} {A C : Db ℓ X}
    {B P : ℤ → Heart ℓ X} {K : ℤ → Heart ℓ Y} {n : ℤ}

variable (c : Retract C A) (s : ∀ i, Retract (B i) (P i))
    (a : ∀ i, (P i).obj⟦-i⟧ ⟶ C) (b : ∀ i, C ⟶ (P i).obj⟦-i⟧)

variable (g : Y ⟶ X)
    (δ : ∀ i, (K i).obj⟦n - i⟧ ≅ (pull ℓ g).obj ((B i).obj⟦-i⟧))
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)

/-- The action on consecutive support columns defined over the local base.
It depends on neither a row index nor a choice of geometric point. -/
def pullColumnEntry (T : (pull ℓ g).obj A ⟶ ((pull ℓ g).obj A) ⟦(-1 : ℤ)⟧)
    (i : ℤ) : K i ⟶ K (i - 1) :=
  capMatrixEntry (u := n - i) (v := n - (i - 1)) (by omega)
    (pullColumnIn c s a g δ i) (pullColumnOut c s b g δ (i - 1)) T

theorem pullColumnEntry_apply (T : (pull ℓ g).obj A ⟶ ((pull ℓ g).obj A) ⟦(-1 : ℤ)⟧)
    (j i : ℤ) (z : (heartStalk ℓ y (-j + n)).obj (K i)) :
    capCellOut c s b x j (i - 1) (i - j - 1) (by omega)
      (localCapMap ℓ g θ A T (i - j)
        (capCellIn c s a x j i ((pullColumnIso g δ θ j i).hom z))) =
      (pullColumnIso g δ θ j (i - 1)).hom
        ((heartStalk ℓ y (-j + n)).map (pullColumnEntry c s a b g δ T i) z) := by
  let e := capColumnShift ℓ y (n - i) (i - j) (-j + n) (by omega)
  have h := capMatrixEntry_stalk (K := K i) (L := K (i - 1))
    (u := n - i) (v := n - (i - 1)) y (by omega)
    (pullColumnIn c s a g δ i) (pullColumnOut c s b g δ (i - 1)) T
    (i - j) (-j + n) (by omega)
  have q := congrArg (fun f => (e.app (K i).obj).inv ≫ f) h
  change _ = (e.app (K i).obj).inv ≫ (e.app (K i).obj).hom ≫ _ at q
  rw [Iso.inv_hom_id_assoc] at q
  change capCellOut c s b x j (i - 1) (i - j - 1) (by omega) ((compareStalk ℓ g θ (i - j - 1)).inv.app A
    ((capStalkShift ℓ y (i - j)).hom.app ((pull ℓ g).obj A)
      ((stalk ℓ Y y (i - j)).map T ((compareStalk ℓ g θ (i - j)).hom.app A
        (capCellIn c s a x j i ((pullColumnIso g δ θ j i).hom z)))))) = _
  rw [pullColumnIn_apply, pullColumnOut_apply]
  exact congrArg ((pullColumnIso g δ θ j (i - 1)).hom) (ConcreteCategory.congr_hom q z)

variable {G : Heart ℓ Y ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}

/-- Coordinates for a functor naturally isomorphic to evaluation on the
local base, for example evaluation after restriction to an open. -/
def pullColumnEquiv (j : ℤ) (ρ : G ≅ heartStalk ℓ y (-j + n)) (i : ℤ) :
    G.obj (K i) ≃ₗ[PadicAlgCl ℓ] rowCell ℓ B x j i :=
  (ρ.app (K i) ≪≫ pullColumnIso g δ θ j i).toLinearEquiv

variable {H : Db ℓ X} {j : ℤ}
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)}

/-- One local lift gives the column values of the resulting cap operator
simultaneously for any such evaluation. -/
theorem HasColumnValues.of_pull (coord : StalkRowCoordinates ℓ C P a b x e)
    (ρ : G ≅ heartStalk ℓ y (-j + n)) (ht : capSections.PreservesTensors θ)
    (μ : H ⊗ A ⟶ A) (v : stalkSpace ℓ H x (-1))
    (u : (𝟙_ (Db ℓ Y)) ⟦(1 : ℤ)⟧ ⟶ (pull ℓ g).obj H)
    (hu : capClassValue ℓ Y y ((pull ℓ g).obj H) u = (compareStalk ℓ g θ (-1)).hom.app H v) :
    HasColumnValues (B := B) (x := x) (m := -j) G (pullColumnEquiv g δ θ j ρ)
      (pullColumnEntry c s a b g δ (capGenerator ℓ (pullCapAction ℓ g μ) u))
      ((capRowOut c s e j).comp ((derivedCap μ x v).comp (capRowIn c s e j))) := by
  apply HasColumnValues.of_local (j := j) coord g θ ht μ v u hu
  intro i z
  let T := capGenerator ℓ (pullCapAction ℓ g μ) u
  exact (pullColumnEntry_apply c s a b g δ θ T j i (ρ.hom.app (K i) z)).trans
    (congrArg (pullColumnIso g δ θ j (i - 1)).hom
      (ConcreteCategory.congr_hom (ρ.hom.naturality (pullColumnEntry c s a b g δ T i)) z).symm)

end Langlands.Ngo.Nonstandard
