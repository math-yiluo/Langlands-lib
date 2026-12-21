import Langlands.Endoscopy.GenericIntertwining.RationalWall
import Langlands.Representation.Aubert.General.NestedParabolicModulus
import Langlands.GroupScheme.Dynamic.PositivePowers
import Langlands.GroupScheme.Dynamic.OppositeIntersection
import Langlands.GroupScheme.Rational.StandardRestrictedConjugation
import Langlands.GroupScheme.Rational.DynamicNestedParabolicDecompositionProof

/-! # The subgroup integrated over at a wall -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open InversionProduct ClassicalTable SignedPermutation Plancherel.DynamicOppositeStandardIntertwining

universe u
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}

local notation "Y" => (CommGroupScheme.toGrp (Gm (Spec (CommRingCat.of k))) ⟶ G)
local notation "X₀" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "Γ" => (X₀ ⟶ G.X)
local notation "λ₀" t:max => CommGroupScheme.groupHom t ≫ i

/-- On the centralizer of a positive combination, the second radical lies
in the opposite of the first. -/
private theorem opposite_on_levi (t e w : cocharacterLattice S) {a b : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hw : w = b • t + a • e) :
    levi (λ₀ w) ⊓ radical (λ₀ e) ≤ oppositeRadical (λ₀ t) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro x hx
  have h := Dynamic.mem_unipotent_add_iff_of_mem_centralizer i (b • (-t)) w x hx.1
  have he : b • (-t) + w = a • e := by rw [hw, smul_neg, neg_add_cancel_left]
  rw [he, Dynamic.unipotent_zsmul S i e ha, Dynamic.unipotent_zsmul S i (-t) hb,
    groupHom_neg_comp_eq_oppositeCocharacter] at h
  exact h.mp hx.2

omit [IsAffineHom G.X.hom] in
private theorem wall_product (hG : IsConnectedReductive G) {χ ψ : Y}
    (h : Dynamic.IsCompatibleNestedPair χ ψ) :
    (radical χ : Set Γ) = ((levi ψ ⊓ radical χ : Subgroup Γ) : Set Γ) * (radical ψ : Set Γ) :=
  (dynamicNestedParabolicDecomposition k G hG χ ψ h X₀).2.2.2.2.2.1

private theorem intersection (hG : IsConnectedReductive G) {χ ψ ω : Y}
    (hχ : Dynamic.IsCompatibleNestedPair χ ω) (hψ : Dynamic.IsCompatibleNestedPair ψ ω)
    (ho : levi ω ⊓ radical ψ ≤ oppositeRadical χ) :
    radical ψ ⊓ oppositeRadical χ = levi ω ⊓ radical ψ := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine le_antisymm ?_ (le_inf inf_le_right ho)
  intro x hx
  have hx' : x ∈ (radical ψ : Set Γ) := hx.1
  rw [wall_product hG hψ] at hx'
  obtain ⟨l, hl, u, hu, rfl⟩ := hx'
  have hminus : u ∈ oppositeRadical χ := by
    have h := (oppositeRadical χ).mul_mem ((oppositeRadical χ).inv_mem (ho hl)) hx.2
    rwa [inv_mul_cancel_left] at h
  have hU : radical ω ≤ radical χ := Aubert.General.NestedParabolic.unipotent_le (wall_product hG hχ)
  have he := Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic χ hminus
    (Dynamic.unipotent_le_parabolic χ X₀ (hU hu))
  change l * u ∈ levi ω ⊓ radical ψ
  rw [he, mul_one]
  exact hl

variable {m : ℕ} {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}
    {s t e : cocharacterLattice S}

/-- The outer radical is the common radical. The two inner radicals are the
two complementary intersections used by the direct intertwining integrals. -/
theorem BlockPairings.wall_radicals (H : BlockPairings i s t e d₀ d₁ d₂ v σ)
    (move : MaximalMove v σ r) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    let ω := λ₀ (wall t e d₁ d₂ v σ r)
    radical (λ₀ t) ⊓ radical (λ₀ e) = radical ω ∧
      radical (λ₀ e) ⊓ oppositeRadical (λ₀ t) = levi ω ⊓ radical (λ₀ e) ∧
      radical (λ₀ t) ⊓ oppositeRadical (λ₀ e) = levi ω ⊓ radical (λ₀ t) := by
  obtain ⟨ht, he⟩ := H.nested_wall move hG hi
  obtain ⟨ha, hb⟩ := BlockWeights.crossing move d₁ d₂
  refine ⟨le_antisymm ?_ ?_, intersection hG ht he ?_, intersection hG he ht ?_⟩
  · let : Smooth G.X.hom := hG.smooth
    apply RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots hG.smooth hG.connectedSpace
      hi.isSplitSubtorus.1 i
    intro α hα h
    exact (H.wall_signs move hα.1).1.mpr ⟨h, hα.2⟩
  · exact le_inf (Aubert.General.NestedParabolic.unipotent_le (wall_product hG ht))
      (Aubert.General.NestedParabolic.unipotent_le (wall_product hG he))
  · exact opposite_on_levi t e _ ha (neg_pos.mpr hb) rfl
  · exact opposite_on_levi e t _ (neg_pos.mpr hb) ha (add_comm _ _)

/-- Change the ambient subgroup from the target radical to the wall Levi,
keeping the rational point fixed. -/
def BlockPairings.innerCoordinates [TopologicalSpace Γ]
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    (oppositeRadical (λ₀ t)).subgroupOf (radical (λ₀ e)) ≃ₜ*
      (radical (λ₀ e)).subgroupOf (levi (λ₀ (wall t e d₁ d₂ v σ r))) where
  toFun x := ⟨⟨x.val.val, (le_of_eq (H.wall_radicals move hG hi).2.1
    (show x.val.val ∈ radical (λ₀ e) ⊓ oppositeRadical (λ₀ t) from
      ⟨x.val.property, x.property⟩)).1⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, (le_of_eq (H.wall_radicals move hG hi).2.1.symm
    (show x.val.val ∈ levi (λ₀ (wall t e d₁ d₂ v σ r)) ⊓ radical (λ₀ e) from
      ⟨x.val.property, x.property⟩)).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
