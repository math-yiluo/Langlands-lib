import Langlands.Endoscopy.Weighted.PlaceChamberCells
import Langlands.Endoscopy.Weighted.CompactCellLabels

/-! # Summing the local class invariants in the product of chamber tables -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection InvariantCut
open scoped ValuativeRel
universe u t v' v w a b c x y
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000

namespace HeightBlock.ChamberCells
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Submodule ℝ V} {R : Finset V} {B : HeightBlock.{w,x,y} a}
  {Z : Type*} [AddCommGroup Z]

/-- A class invariant valued in the group of twists, with the specified
class character and common discriminant factor. -/
structure ClassLabels (A : B.ChamberCells R) (χ : AddChar Z ℂ) (d : ℝ) where
  labels : A.Labels
  inv : B.C → Z
  eval : ∀ c, labels.coeff c = χ (inv c)
  factor : labels.factor = d

namespace ClassLabels
variable {A : B.ChamberCells R} {χ : AddChar Z ℂ} {d : ℝ}

def point (a : Submodule ℝ V) (R : Finset V) (χ : AddChar Z ℂ) :
    (ChamberCells.point.{w,x,y} a R 1).ClassLabels χ 1 :=
  ⟨Labels.point _ _ 1, fun _ => 0, fun _ => (χ.map_zero_eq_one).symm, rfl⟩

def product {C : HeightBlock.{w,u,t} a} {A' : C.ChamberCells R} {d' : ℝ}
    (D : A.ClassLabels χ d) (D' : A'.ClassLabels χ d') (hs : ∀ c, MeasureTheory.SFinite (C.ν c)) :
    (A.product A' hs).ClassLabels χ (d * d') where
  labels := D.labels.product D'.labels hs
  inv c := D.inv c.1 + D'.inv c.2
  eval c := by
    rw [χ.map_add_eq_mul, ← D.eval, ← D'.eval]
    rfl
  factor := congrArg₂ (· * ·) D.factor D'.factor

def transport {B' : HeightBlock.{w,x,y} a} (h : B' = B) (D : A.ClassLabels χ d) :
    (Eq.mpr (congrArg (fun T : HeightBlock.{w,x,y} a => T.ChamberCells R) h) A).ClassLabels χ d := by
  subst B'
  exact D

theorem residual (D : A.ClassLabels χ d) (b : ℂ) (q r : ℕ) (c : B.C) (j : A.I c) :
    A.residual D.inv χ b q r c j = b * (q : ℂ) ^ r * d * Nat.card (D.labels.X c j) := by
  rw [D.labels.residual D.inv χ D.eval, D.factor]

end ClassLabels
end HeightBlock.ChamberCells

variable {Γ : Type v} [Group Γ] {D : BasedDatum.{a,b,c}}
  {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}

variable [Finite Γ] {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

namespace RootInduction.LocalData
variable {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hd : LeviDirections σ M} {hc : E.HasChamber} {he : InvariantFrame σ e}

namespace LocalFactor
open HeightBlock.ChamberCells
variable (W : L.LocalFactor.{u,t,v'} hw hg hc) (he : InvariantFrame σ e)
  {Z : Type*} [AddCommGroup Z] (χ : AddChar Z ℂ)

def originalFactor : ℝ := W.X.U.halfDensity (E.localImage W.f W.b)

/-- The local invariant and its compatibility with the character of an auxiliary place. -/
structure ClassMap where
  inv : LeviClasses (W.X.U.y (E.localImage W.f W.b)) → Z
  eval : ∀ c, W.X.character W.b c = χ (inv c)

def originalLabels (I : W.ClassMap χ) :
    (W.cellsAuxiliary he).original.ClassLabels χ W.originalFactor :=
  ClassLabels.transport (W.represents he).original
    ⟨LocalLieFamily.globalLabels _ _ _ _ _ _ W.X.normalized.standard, I.inv, I.eval, rfl⟩

def originalList (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc))
    (I : ∀ X ∈ W :: Ws, X.ClassMap χ) :
    (W.cellsProductList he Ws).original.ClassLabels χ (((W :: Ws).map originalFactor).prod) := by
  induction Ws generalizing W with
  | nil =>
    rw [show ([W].map originalFactor).prod = W.originalFactor by simp]
    exact W.originalLabels he χ (I W List.mem_cons_self)
  | cons X Xs ih =>
    exact ClassLabels.product (W.originalLabels he χ (I W List.mem_cons_self))
      (ih X fun Y hy => I Y (List.mem_cons_of_mem _ hy))
      ((X.auxiliary he).productList (Xs.map (fun Y => Y.auxiliary he))).remove.admissible.sfinite

def originalAuxiliary (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc))
    (I : ∀ X ∈ Ws, X.ClassMap χ) :
    (cellsProduct he Ws).original.ClassLabels χ ((Ws.map originalFactor).prod) := by
  cases Ws with
  | nil => exact ClassLabels.point _ _ χ
  | cons W Ws => exact W.originalList he χ Ws I

/-- Retain the given class invariant at the distinguished place and add the
invariants of the auxiliary classes in list order. -/
def originalProducts (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc))
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized) (b : RegularParameter π ρ S)
    (i : LeviClasses (L.U.y (E.image b)) → Z) (heval : ∀ c, L.character b c = χ (i c))
    (I : ∀ X ∈ Ws, X.ClassMap χ) :
    (cellsProducts he Ws h hi b).original.ClassLabels χ
      (L.U.halfDensity (E.image b) * (Ws.map originalFactor).prod) :=
  ClassLabels.product
    (A := L.U.localCells (E.image b) (L.character b))
    ⟨L.U.localLabels (E.image b) (L.character b) h.standard, i, heval, rfl⟩
    (originalAuxiliary he χ Ws I) (product he Ws).remove.admissible.sfinite

end LocalFactor
end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
