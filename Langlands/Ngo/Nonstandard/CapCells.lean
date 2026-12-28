import Langlands.Ngo.Nonstandard.ColumnComparison
import Langlands.Ngo.Nonstandard.CapMapUpper

/-! # The diagonal cap operator on a homogeneous perverse cell -/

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
    {A C H : Db ℓ X} {B P : ℤ → Heart ℓ X} (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    {x : X} {j : ℤ}
    (a : ∀ n, (P n).obj⟦-n⟧ ⟶ C) (b : ∀ n, C ⟶ (P n).obj⟦-n⟧)
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)}

/-- Inclusion into the homogeneous part of the ambient stalk. -/
def capCellIn (x : X) (j n : ℤ) (z : rowCell ℓ B x j n) : stalkSpace ℓ A x (n - j) :=
  (stalk ℓ X x (n - j)).map (a n ≫ c.i) ((cellShift ℓ P x j n (n - j) rfl).symm
    ((heartStalk ℓ x (-j)).map (s n).i z))

/-- Projection from total degree `m` to the specified support cell. -/
def capCellOut (x : X) (j n m : ℤ) (h : n - j = m) (z : stalkSpace ℓ A x m) :
    rowCell ℓ B x j n :=
  (heartStalk ℓ x (-j)).map (s n).r (cellShift ℓ P x j n m h
    ((stalk ℓ X x m).map (c.r ≫ b n) z))

variable {a b c s}

theorem capRowIn_cell (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    (coord : StalkRowCoordinates ℓ C P a b x e) (j n : ℤ) (z : rowCell ℓ B x j n) :
    capRowIn c s e j (DirectSum.of (rowCell ℓ B x j) n z) =
      DirectSum.of (stalkSpace ℓ A x) (n - j) (capCellIn c s a x j n z) := by
  change stalkTotalMap ℓ x c.i (e.symm (DirectSum.of (fun l : ℤ => supportRow ℓ P x (-l)) j
    (supportRowMap ℓ x (-j) (fun n => (s n).i) _))) = _
  rw [supportRowMap, DirectSum.lmap_of, (coord j n (n - j) rfl).1, stalkTotalMap,
    DirectSum.lmap_of, capCellIn, Functor.map_comp]
  rfl

theorem capRowOut_cell (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    (coord : StalkRowCoordinates ℓ C P a b x e) (j n m : ℤ) (h : n - j = m)
    (z : stalkSpace ℓ A x m) :
    capRowOut c s e j (DirectSum.of (stalkSpace ℓ A x) m z) =
      DirectSum.of (rowCell ℓ B x j) n (capCellOut c s b x j n m h z) := by
  change supportRowMap ℓ x (-j) (fun n => (s n).r)
    (e (stalkTotalMap ℓ x c.r (DirectSum.of (stalkSpace ℓ A x) m z)) j) = _
  rw [stalkTotalMap, DirectSum.lmap_of, (coord j n m h).2, supportRowMap,
    DirectSum.lmap_of, capCellOut, Functor.map_comp]
  rfl

variable {K : ℤ → Heart ℓ Y} {G : Heart ℓ Y ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    {d : ∀ i, G.obj (K i) ≃ₗ[PadicAlgCl ℓ] rowCell ℓ B x j i} {f : ∀ i, K i ⟶ K (i - 1)}

/-- Homogeneity excludes all other output columns on this row. -/
theorem HasColumnValues.of_homogeneous (coord : StalkRowCoordinates ℓ C P a b x e)
    {D : Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)}
    (L : ∀ m, stalkSpace ℓ A x m → stalkSpace ℓ A x (m - 1))
    (hom : ∀ m z, D (DirectSum.of (stalkSpace ℓ A x) m z) =
      DirectSum.of (stalkSpace ℓ A x) (m - 1) (L m z))
    (cell : ∀ i z, capCellOut c s b x j (i - 1) (i - j - 1) (by omega)
      (L (i - j) (capCellIn c s a x j i (d i z))) = d (i - 1) ((G.map (f i)).hom z)) :
    HasColumnValues (B := B) (x := x) (m := -j) G d f
      ((capRowOut c s e j).comp (D.comp (capRowIn c s e j))) := by
  intro i z
  change capRowOut c s e j (D (capRowIn c s e j (DirectSum.of (rowCell ℓ B x j) i (d i z)))) =
    DirectSum.of (rowCell ℓ B x j) (i - 1) (d (i - 1) ((G.map (f i)).hom z))
  rw [capRowIn_cell c s coord, hom, capRowOut_cell c s coord j (i - 1) _ (by omega), cell]

/-- A single local lift of the Tate class supplies the homogeneous maps
for all the columns. Only the indicated matrix coefficients remain. -/
theorem HasColumnValues.of_local [TopologicalSpace.NoetherianSpace Y] {y : Y}
    (coord : StalkRowCoordinates ℓ C P a b x e) (g : Y ⟶ X)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (ht : capSections.PreservesTensors θ) (μ : H ⊗ A ⟶ A) (v : stalkSpace ℓ H x (-1))
    (u : (𝟙_ (Db ℓ Y)) ⟦(1 : ℤ)⟧ ⟶ (pull ℓ g).obj H)
    (hu : capClassValue ℓ Y y ((pull ℓ g).obj H) u = (compareStalk ℓ g θ (-1)).hom.app H v)
    (cell : ∀ i z, capCellOut c s b x j (i - 1) (i - j - 1) (by omega)
      (localCapMap ℓ g θ A (capGenerator ℓ (pullCapAction ℓ g μ) u) (i - j)
        (capCellIn c s a x j i (d i z))) = d (i - 1) ((G.map (f i)).hom z)) :
    HasColumnValues (B := B) (x := x) (m := -j) G d f
      ((capRowOut c s e j).comp ((derivedCap μ x v).comp (capRowIn c s e j))) := by
  exact of_homogeneous coord (fun m z => localCapMap ℓ g θ A
    (capGenerator ℓ (pullCapAction ℓ g μ) u) m z)
    (derivedCap.local_of g θ μ ht (derivedCap.preservesPairing g μ) v u hu) cell

end Langlands.Ngo.Nonstandard
