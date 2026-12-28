import Langlands.Endoscopy.Weighted.DiagonalClassLabels

/-! # Class sums retaining the chosen map of each branch -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial
open scoped ValuativeRel

universe u v a b c w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

open LocalData.LocalFactor
namespace FiniteLift
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {r : ℕ} [NeZero r] {B : E.DiagonalModel π r} (L : E.LocalData A π e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
  (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
  {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)
  (R : TameResultant B.k D.datum E.endoscopicDatum)
  {F₀ E₀ : Type u} [Field F₀] [Field E₀]
  [Algebra (B.twist.P.deckFixed true) F₀] [IsFractionRing (B.twist.P.deckFixed true) F₀]
  [Algebra (B.twist.P.rationalPatch true) E₀] [IsFractionRing (B.twist.P.rationalPatch true) E₀]
  [Algebra F₀ E₀] [IsScalarTower (B.twist.P.deckFixed true) F₀ E₀] [Algebra B.k F₀]
  (U : B.FiniteLift F₀ E₀ x)

open HeightBlock.ChamberCells
variable {hx} (T : B.BranchList p hx) (ht : Transverse.{u,v,u} B R x)

local notation "atPlace" => T.exceptionalFactor L hw hg hc he H R ht
local notation "χ" => U.classCharacter

/-- The map attached to the branch chosen above the specified exceptional point. -/
def exceptionalClassMap (q : ↥(B.exceptionalPlaces hx)) : (atPlace q).ClassMap χ :=
  U.branchClassMap L hw hg hc he H hx R (T.branch q).toBranch (T.branch q).tame (T.order ht q).2

/-- Label the head and then each exceptional place in order, keeping the branch
information even if two factors of the product are equal. -/
def branchListLabels (W : L.LocalFactor.{u,u,u} hw hg hc) (I : W.ClassMap χ) (qs : List ↥(B.exceptionalPlaces hx)) :
    (W.cellsProductList he (qs.map atPlace)).original.ClassLabels χ
      (((W :: qs.map atPlace).map originalFactor).prod) := by
  induction qs generalizing W with
  | nil =>
    rw [show (W :: [].map atPlace).map originalFactor = [W.originalFactor] from rfl,
      List.prod_singleton]
    exact W.originalLabels he χ I
  | cons q qs ih =>
    exact ClassLabels.product (W.originalLabels he χ I)
      (ih (atPlace q) (U.exceptionalClassMap L hw hg hc he H R T ht q))
      (((atPlace q).auxiliary he).productList
        ((qs.map atPlace).map (fun Y => Y.auxiliary he))).remove.admissible.sfinite

theorem branchListLabels_cons (W : L.LocalFactor.{u,u,u} hw hg hc) (I : W.ClassMap χ)
    (q : ↥(B.exceptionalPlaces hx)) (qs : List ↥(B.exceptionalPlaces hx))
    (c : (W.auxiliary he).remove.block.C)
    (d : (((atPlace q).auxiliary he).productList
      ((qs.map atPlace).map (fun Y => Y.auxiliary he))).remove.block.C) :
    (U.branchListLabels L hw hg hc he H R T ht W I (q :: qs)).inv (c, d) =
      (W.originalLabels he χ I).inv c +
      (U.branchListLabels L hw hg hc he H R T ht (atPlace q)
        (U.exceptionalClassMap L hw hg hc he H R T ht q) qs).inv d := rfl

/-- Start the auxiliary product with the scaled branch at infinity. -/
def auxiliaryBranchLabels :
    (cellsProduct he (T.factors L hw hg hc he H R ht)).original.ClassLabels χ
      (((T.factors L hw hg hc he H R ht).map originalFactor).prod) :=
  U.branchListLabels L hw hg hc he H R T ht _
    (U.branchClassMap L hw hg hc he H hx R B.splitAuxiliary
      (by rw [Nat.card_unique]; exact (Fact.out : p.Prime).not_dvd_one)
      ((splitAuxiliary_order hx R).le.trans zero_le_one)) T.places

/-- Class labels for the full original row using the specific local transport
at the distinguished place, the split branch and each listed closed branch. -/
def branchProductLabels (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    {b : RegularParameter π ρ S} (hb : B.Represents x b) :
    (cellsProducts he (T.factors L hw hg hc he H R ht) h hi b).original.ClassLabels χ
      (L.U.halfDensity (E.image b) * ((T.factors L hw hg hc he H R ht).map originalFactor).prod) :=
  have hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure F) p]
  ClassLabels.product
    (A := L.U.localCells (E.image b) (L.character b))
    ⟨L.U.localLabels (E.image b) (L.character b) h.standard,
      U.distinguishedClass hW hb (L.isCharacter b),
      U.eval_distinguishedClass hW hb (L.isCharacter b), rfl⟩
    (U.auxiliaryBranchLabels L hw hg hc he H R T ht)
    (product he (T.factors L hw hg hc he H R ht)).remove.admissible.sfinite


theorem branchProductLabels_inv (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    {b : RegularParameter π ρ S} (hb : B.Represents x b)
    (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (c : (L.U.family.data (E.image b)).C)
    (d : (product he (T.factors L hw hg hc he H R ht)).remove.block.C) :
    (U.branchProductLabels L hw hg hc he H R T ht h hi hb).inv (c, d) =
      U.distinguishedClass hW hb (L.isCharacter b) c +
        (U.auxiliaryBranchLabels L hw hg hc he H R T ht).inv d := rfl

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
