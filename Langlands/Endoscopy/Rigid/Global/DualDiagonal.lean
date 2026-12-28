import Langlands.Endoscopy.Rigid.Global.ReductiveSum
import Langlands.Endoscopy.Rigid.RefinedCenter
import Mathlib.Algebra.BigOperators.Finprod

/-! # The dual diagonal for the plus centers

Kaletha, *Global rigid inner forms*, §4.1. The local plus quotients project
to the global one, and their character maps are dual to summation.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData GroupScheme.AlgebraicFundamentalGroup Multiplicative

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  {X : ReductiveObject F} (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q)
  (v : Place F)

local notation "C" => reductiveCoefficients h
local notation "P" => absoluteSystem ιF
local notation "hv" => completedReductivePair_valid X v h
local notation "e" => fundamentalCompletion ιF v a.target h.reductive_bar

/-- Passage from the decomposition-group augmentation quotient to the global quotient. -/
def plusProjection : YbarPlusRed hv →ₗ[ℤ] YbarPlusRed h :=
  (Submodule.quotEquivOfEq _ _ (reductiveCoefficients_full h)).toLinearMap.comp
    (((C).toFull ((P).dot v)).comp (completedReductivePlus ιF h a v).symm.toLinearMap)

theorem plusProjection_mk (y : fundamentalGroup F X.Gbar (AlgebraicClosure F) h.reductive_bar) :
    plusProjection ιF h a v (Submodule.Quotient.mk (e y)) = Submodule.Quotient.mk y := by
  rw [← completedReductivePlus_mk ιF h a v y]
  unfold plusProjection
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, toFull_mk]
  rfl

theorem plusProjection_surjective : Function.Surjective (plusProjection ιF h a v) := by
  intro x
  obtain ⟨y, rfl⟩ := (augmentationImageRed h).mkQ_surjective x
  exact ⟨_, plusProjection_mk ιF h a v y⟩

/-- Component of the diagonal at `v`, on the full groups of complex points. -/
def diagonalPlus : ReductiveDualPlus h →* ReductiveDualPlus hv where
  toFun s := s.comp (AddMonoidHom.toMultiplicative (plusProjection ιF h a v).toAddMonoidHom)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diagonalPlus_apply (s : ReductiveDualPlus h) (x : YbarPlusRed hv) :
    diagonalPlus ιF h a v s (ofAdd x) = s (ofAdd (plusProjection ιF h a v x)) := rfl

theorem diagonalPlus_injective : Function.Injective (diagonalPlus ιF h a v) := by
  intro s t hst
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy⟩ := plusProjection_surjective ιF h a v x.toAdd
  have he := DFunLike.congr_fun hst (ofAdd y)
  rwa [diagonalPlus_apply, diagonalPlus_apply, hy, ofAdd_toAdd] at he

theorem diagonalPlus_sameComponent {s t : ReductiveDualPlus h} (hst : SameComponent s t) :
    SameComponent (diagonalPlus ιF h a v s) (diagonalPlus ιF h a v t) := by
  intro x hx
  exact hst _ (onTorsion (plusProjection ιF h a v) ⟨x, hx⟩).property

open private equiv_sum from Langlands.Endoscopy.Rigid.Global.ReductiveLocalization

/-- Evaluate summation using any finite set containing the support. -/
theorem reductiveSum_val (x : DirectSum (Place F) (LocalReductiveLattice h))
    (S : Finset (Place F)) (hs : ∀ w ∉ S, x w = 0) :
    (reductiveSum ιF h a x).val = ∑ w ∈ S, plusProjection ιF h a w (x w).val := by
  classical
  have hz : ∀ w ∉ S, reductiveToFamily ιF h a x w = 0 := by
    intro w hw
    change toStabilizerTor ιF h a w (x w) = 0
    rw [hs w hw, map_zero]
  change Submodule.quotEquivOfEq _ _ (reductiveCoefficients_full h)
    ((P).sumMap C (reductiveToFamily ιF h a x)).val = _
  rw [PlaceSystem.sumMap_eq _ _ _ S hz, equiv_sum]
  rfl

/-- Duality of the diagonal and summation, without any choice of norm representatives. -/
theorem diagonalPlus_product (s : ReductiveDualPlus h)
    (x : DirectSum (Place F) (LocalReductiveLattice h)) :
    (∏ᶠ w, diagonalPlus ιF h a w s (ofAdd (x w).val)) =
      s (ofAdd (reductiveSum ιF h a x).val) := by
  classical
  have hs : ∀ w ∉ x.support, x w = 0 := fun w hw =>
    Classical.byContradiction fun hn => hw (DFinsupp.mem_support_iff.mpr hn)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := x.support) (by
    intro w hw
    by_contra hn
    apply hw
    simp only [hs w hn, Submodule.coe_zero, ofAdd_zero, map_one]),
    reductiveSum_val ιF h a x x.support hs, ofAdd_sum, map_prod]
  rfl

theorem diagonalPlus_localizations (s : ReductiveDualPlus h) (x : ReductivePlusTor ιF h) :
    (∏ᶠ w, diagonalPlus ιF h a w s (ofAdd (reductiveLatticeLocalization ιF h a w x).val)) = 1 := by
  change (∏ᶠ w, diagonalPlus ιF h a w s (ofAdd (reductiveLocalizations ιF h a x w).val)) = 1
  rw [diagonalPlus_product, reductiveSum_localizations, Submodule.coe_zero, ofAdd_zero, map_one]

end Langlands.Endoscopy.Rigid.Global
