import Langlands.Representation.RealReductive.CayleyLeviPositive
import Langlands.Representation.RealReductive.CompactCartanWeight
import Langlands.Representation.RealReductive.CompactCartanDominantParameter

/-! # Counting the paired roots in the relative Lie algebra dimension -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped TensorProduct Classical
open Langlands.LinearLieGroup
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra}

open private density_formula from Langlands.Representation.RealReductive.CompactCartanWeight
open Module

theorem finrank_lieAlgebra_of_positiveSystem {t : LieSubalgebra ℝ R.lieAlgebra}
    (ht : R.IsCompactCartan t) {S : Finset (t →ₗ[ℝ] ℂ)} (hs : R.IsPositiveSystem t S) :
    finrank ℝ R.lieAlgebra = finrank ℝ t + 2 * S.card := by
  obtain ⟨x,hx,he⟩ := hs
  have hp : S = R.compactCartanPositiveFinset ht x := by
    apply Finset.coe_injective
    rw [he, R.coe_compactCartanPositiveFinset ht]
  rw [hp, R.finrank_cartan_eq_rank ht.1, add_comm]
  exact (density_formula ht.isThetaStableCartan
    (R.isCartanPositiveSystem_compactCartanPositiveFinset ht hx)).1.symm

/-- One for the distinguished root and one for each pair of moving roots. -/
def wallRelativeQ {t : LieSubalgebra ℝ R.lieAlgebra} (S : Finset (t →ₗ[ℝ] ℂ))
    (β : t →ₗ[ℝ] ℂ) : ℕ := (wallPairedRoots S β).card + 1

theorem card_wall_partition {t : LieSubalgebra ℝ R.lieAlgebra}
    {S : Finset (t →ₗ[ℝ] ℂ)} {β : t →ₗ[ℝ] ℂ}
    (hI : R.IsInnerType) (ht : R.IsCompactCartan t) (hs : β ∉ S) (hn : -β ∉ S)
    (ha : R.IsPositiveSystem t ((insert β S : Finset _) : Set _))
    (hb : R.IsPositiveSystem t ((insert (-β) S : Finset _) : Set _)) :
    S.card = (wallOrthogonalRoots S β).card + 2 * (wallPairedRoots S β).card := by
  have he := wall_product_pair hI ht hs hn ha hb (fun _ => (2 : ℂ))
  simp only [Finset.prod_const] at he
  rw [← sq, ← pow_mul, ← pow_add] at he
  apply (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  change (2 : ℝ) ^ S.card = 2 ^ ((wallOrthogonalRoots S β).card + 2 * (wallPairedRoots S β).card)
  exact_mod_cast he

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "A" => P.wallLeviCartanEquiv hh hα ht Q hQ
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "V" => P.wallLeviPositiveRoots hh Q hQ S β

include hα ht hQ in
theorem finrank_wallLeviCartan : finrank ℝ k = finrank ℝ B + 1 := by
  rw [← (P.compactWallChart hh).finrank_eq, Module.finrank_prod, Module.finrank_self,
    (A).finrank_eq]

include hα ht hQ ha hg in
set_option maxHeartbeats 1000000 in
theorem finrank_wall_zeroLevi (hI : R.IsInnerType) (hs : β ∉ S) (hn : -β ∉ S)
    (hb : R.IsPositiveSystem k ((insert (-β) S : Finset _) : Set _)) :
    finrank ℝ R.lieAlgebra + 1 = finrank ℝ Q.zeroLevi.lieAlgebra + 4 * wallRelativeQ S β := by
  have ht' := Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
  have hv := P.wallLeviPositiveRoots_isPositiveSystem hh hα ht Q hQ ha hg
  have hcard : (V).card = (wallOrthogonalRoots S β).card :=
    Finset.card_image_iff.mpr (P.wallLeviForm_injOn_orthogonal hh hα ht Q hQ ha hg)
  rw [finrank_lieAlgebra_of_positiveSystem ht ha, finrank_lieAlgebra_of_positiveSystem ht' hv,
    P.finrank_wallLeviCartan hh hα ht Q hQ, hcard, Finset.card_insert_of_notMem hs,
    card_wall_partition hI ht hs hn ha hb, wallRelativeQ]
  omega

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
