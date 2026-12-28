import Langlands.Endoscopy.Weighted.DiagonalBranchProductLabels
import Langlands.Endoscopy.Weighted.DiagonalClassTwists

/-! # Refined characters on the original product of local class labels -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial CentralProjection
open scoped ValuativeRel

universe u v a b c w t y
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

namespace HeightBlock.ChamberCells.ClassLabels
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Submodule ℝ V} {R : Finset V} {B : HeightBlock.{w,t,y} a}
  {Z : Type*} [AddCommGroup Z] {A : B.ChamberCells R} {χ : AddChar Z ℂ} {d : ℝ}

theorem transport_inv_mem {B' : HeightBlock.{w,t,y} a} (h : B' = B)
    (D : A.ClassLabels χ d) {P : Submodule ℤ Z} (hD : ∀ c, D.inv c ∈ P) :
    ∀ c, (transport h D).inv c ∈ P := by
  subst B'
  exact hD

theorem cast_inv_mem {d' : ℝ} (h : d' = d) (D : A.ClassLabels χ d)
    {P : Submodule ℤ Z} (hD : ∀ c, D.inv c ∈ P) :
    ∀ c, (Eq.mpr (congrArg (A.ClassLabels χ) h) D).inv c ∈ P := by
  subst d'
  exact hD

end HeightBlock.ChamberCells.ClassLabels

namespace RootInduction.DiagonalModel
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

section OnePlace
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p] [Algebra B.k K] [Algebra B.k (SeparableClosure K)]
  [IsScalarTower B.k K (SeparableClosure K)] {Δ : Type u} [Group Δ] [Finite Δ]
  {δ : UnramifiedQuotient K Δ} (P : B.Branch δ) (hΔ : ¬ p ∣ Nat.card Δ)
  (hs : algebraicExtensionAddValuation K (SeparableClosure K)
    (aeval (P.values x) (E.reducedDiscriminant B.data.T R)) ≤ 1)

theorem branchClassMap_mem :
    ∀ c, (U.branchClassMap L hw hg hc he H hx R P hΔ hs).inv c ∈ U.fineRelations M := by
  have hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure K) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure K) p]
  let W := P.localFactor L hw hg hc he H hx R hΔ hs
  have hb := P.localFactor_represents L hw hg hc he H hx R hΔ hs
  let Y := (U.branchLift_nonempty P hx).some
  let A := (W.X.isCharacter W.b _ (Y.orbit hW hb)).1.some
  exact U.localClass_mem A (Y.actsThrough hW A) W.X.normalized.levi

end OnePlace

open HeightBlock.ChamberCells
variable {hx} (T : B.BranchList p hx) (ht : Transverse.{u,v,u} B R x)

local notation "atPlace" => T.exceptionalFactor L hw hg hc he H R ht
local notation "χ" => U.classCharacter

theorem originalLabels_mem (W : L.LocalFactor.{u,u,u} hw hg hc) (I : W.ClassMap χ)
    (hI : ∀ c, I.inv c ∈ U.fineRelations M) :
    ∀ c, (W.originalLabels he χ I).inv c ∈ U.fineRelations M := by
  unfold originalLabels
  exact ClassLabels.transport_inv_mem _ _ hI

theorem branchListLabels_mem (W : L.LocalFactor.{u,u,u} hw hg hc) (I : W.ClassMap χ)
    (hI : ∀ c, I.inv c ∈ U.fineRelations M) (qs : List ↥(B.exceptionalPlaces hx)) :
    ∀ c, (U.branchListLabels L hw hg hc he H R T ht W I qs).inv c ∈ U.fineRelations M := by
  induction qs generalizing W with
  | nil =>
    unfold branchListLabels
    exact ClassLabels.cast_inv_mem List.prod_singleton _ (U.originalLabels_mem L hw hg hc he W I hI)
  | cons q qs ih =>
    rintro ⟨c, d⟩
    rw [branchListLabels_cons]
    exact (U.fineRelations M).add_mem (U.originalLabels_mem L hw hg hc he W I hI c)
      (ih (atPlace q) (U.exceptionalClassMap L hw hg hc he H R T ht q)
        (U.branchClassMap_mem L hw hg hc he H hx R (T.branch q).toBranch (T.branch q).tame
          (T.order ht q).2) d)

theorem auxiliaryBranchLabels_mem :
    ∀ c, (U.auxiliaryBranchLabels L hw hg hc he H R T ht).inv c ∈ U.fineRelations M :=
  U.branchListLabels_mem L hw hg hc he H R T ht _ _
    (U.branchClassMap_mem L hw hg hc he H hx R B.splitAuxiliary
      (by rw [Nat.card_unique]; exact (Fact.out : p.Prime).not_dvd_one)
      ((splitAuxiliary_order hx R).le.trans zero_le_one)) T.places

variable (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    {b : RegularParameter π ρ S} (hb : B.Represents x b)

theorem branchProductLabels_mem :
    ∀ c, (U.branchProductLabels L hw hg hc he H R T ht h hi hb).inv c ∈ U.fineRelations M := by
  have hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure F) p]
  rintro ⟨c, d⟩
  rw [branchProductLabels_inv _ _ _ _ _ _ _ _ _ _ _ _ _ hW]
  let A := (L.isCharacter b _ (U.lift.localVector_orbit hW hb)).1.some
  exact (U.fineRelations M).add_mem
    (U.localClass_mem A (U.distinguished_action hW A) h.levi c)
    (U.auxiliaryBranchLabels_mem L hw hg hc he H R T ht d)

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {G : LeviSpaces ι V} {C : E.Cuts ι} (H' : C.Centers G) (L' : ι)
    (A' : (H'.coset.lifts L').Refinement) (s : A'.Fine)

/-- Every refined twist labels the original cells with the same invariant and coefficients. -/
def refinedProductLabels :
    (cellsProducts he (T.factors L hw hg hc he H R ht) h hi b).original.ClassLabels
      (U.refinedCharacter H' L' A' s)
      (L.U.halfDensity (E.image b) * ((T.factors L hw hg hc he H R ht).map originalFactor).prod) :=
  let Y := U.branchProductLabels L hw hg hc he H R T ht h hi hb
  ⟨Y.labels, Y.inv, fun c => (Y.eval c).trans
    (U.refinedCharacter_eq H' L' A' s (U.branchProductLabels_mem L hw hg hc he H R T ht h hi hb c)).symm,
    Y.factor⟩

end FiniteLift
end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
