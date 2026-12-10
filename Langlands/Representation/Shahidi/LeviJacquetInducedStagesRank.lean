import Langlands.Representation.Shahidi.LeviJacquetFlatSwapTarget
import Langlands.Representation.Shahidi.LeviJacquetInducedStagesMap
import Langlands.Representation.Shahidi.LeviJacquetRankInducedMap

/-!
# Induced maps with rank transport of the coarse target
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Whittaker

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
  {V₁ V₂ W₁ W₂ : Type uW}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
  {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
  {σ₁ : Representation ℂ (GeneralLinear (m' + 1) F.Carrier) W₁}
  {σ₂ : Representation ℂ (GeneralLinear (n' + 1) F.Carrier) W₂}

local notation "T" => F.canonicalTopologicalData
local notation "D" => twoBlockShape m n
local notation "D'" => twoBlockShape m' n'
local notation "h" => congrArg₂ (fun i j : ℕ => i + 1 + (j + 1)) hm hn
local notation "e₁" => reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hm))
local notation "e₂" => reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hn))
local notation "τ₁" => σ₁.comp (MulEquiv.toMonoidHom e₁)
local notation "τ₂" => σ₂.comp (MulEquiv.toMonoidHom e₂)

variable {R : BlockRefinement (twoBlockShape m n)} {R' : BlockRefinement (twoBlockShape m' n')}
  {δ : ∀ i, Blocks.{uF, uV} F.canonicalTopologicalData (R i)}
  {δ' : ∀ i, Blocks.{uF, uV} F.canonicalTopologicalData (R' i)}
  {z : ∀ i, Fin (R i).length → ℂ} {z' : ∀ i, Fin (R' i).length → ℂ}
  (hD : HEq (twoBlockShape m n) (twoBlockShape m' n'))
  (hR : HEq R R') (hδ : HEq δ δ') (hz : HEq z z')

local notation "Q₀" => innerBlocks T D R δ z
local notation "Q₁" => innerBlocks T D' R' δ' z'

set_option maxHeartbeats 1300000 in
/-- Transport the target factor equivalences to the original block ranks.
Both target inducing representations are pulled back by entry-preserving reindexing. -/
def coarseStagesPairFactorsRank
    (Q : letI := (T).topology; ∀ i, (Q₁ i).representation.Equiv (pairFamily σ₁ σ₂ i)) :
    letI := (T).topology
    ∀ i, (Q₀ i).representation.Equiv (pairFamily τ₁ τ₂ i) := by
  let := (T).topology
  subst m'
  subst n'
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hz
  intro i
  refine Representation.Equiv.mk (Q i).toLinearEquiv ?_
  intro g
  have hr (k : ℕ) :
      (reindex (R := F.Carrier) (finCongr (rfl : k = k))).toMonoidHom =
        MonoidHom.id (GeneralLinear k F.Carrier) := by
    rw [reindex_finCongr_rfl]
    rfl
  simpa only [hr, MonoidHom.comp_id] using (Q i).toIntertwiningMap.isIntertwining' g

set_option maxHeartbeats 800000 in
/-- The pulled-back factor equivalence has the same value after identifying
its input section by rank transport. -/
theorem coarseStagesPairFactorsRank_apply
    (Q : letI := (T).topology; ∀ i, (Q₁ i).representation.Equiv (pairFamily σ₁ σ₂ i))
    (i : Fin 2) (x : (Q₀ i).obj) (y : (Q₁ i).obj) (hxy : HEq x y) :
    letI := (T).topology
    coarseStagesPairFactorsRank F hm hn hD hR hδ hz Q i x = Q i y := by
  let := (T).topology
  subst m'
  subst n'
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hxy
  rfl

set_option maxHeartbeats 800000 in
/-- Remove the zero outer twists and identify the two factors with a pair. -/
def zeroTwistPairProductEquiv
    {P₀ : Blocks.{uF, uV} T D}
    (P : letI := (T).topology; ∀ i, (P₀ i).representation.Equiv (pairFamily π₁ π₂ i)) :
    letI := (T).topology
    (induced T D P₀ 0).representation.Equiv (twoBlockInduced F m n π₁ π₂) :=
  letI := (T).topology
  ((T).normalizedProductInducedEquiv D (zeroTwistEquiv T P₀)).trans
    ((T).normalizedProductInducedEquiv D P)

set_option maxHeartbeats 1600000 in
/-- Remove the zero outer twists and transport the induced map to the target
rank. The slot maps are those transported by the factor equivalences. -/
theorem coarseStagesSourceRankCast_inducedBlockMap
    {P₀ : Blocks.{uF, max uF uV} T D}
    (P : letI := (T).topology; ∀ i, (P₀ i).representation.Equiv (pairFamily π₁ π₂ i))
    (Q : letI := (T).topology; ∀ i, (Q₁ i).representation.Equiv (pairFamily σ₁ σ₂ i))
    (A : letI := (T).topology; ∀ i, (P₀ i).representation.IntertwiningMap (Q₀ i).representation)
    (f : induced T D P₀ 0) :
    letI := (T).topology
    let a := inducingMapsUnderFactorEquiv (π := P₀) (π' := Q₀)
      (ρ := pairFamily π₁ π₂) (ρ' := pairFamily τ₁ τ₂) T D A P
      (coarseStagesPairFactorsRank F hm hn (σ₁ := σ₁) (σ₂ := σ₂) hD hR hδ hz Q)
    zeroTwistPairProductEquiv F (P₀ := Q₁) Q
        (coarseStagesSourceRankCast T h hD hR hδ hz
          (inducedBlockMap (B := D) (π := P₀) (π' := Q₀) A 0 f)) =
      twoBlockInducedMapRank F hm hn (π₁ := π₁) (π₂ := π₂) (σ₁ := σ₁) (σ₂ := σ₂)
        (a 0) (a 1) (zeroTwistPairProductEquiv F (P₀ := P₀) P f) := by
  let := (T).topology
  subst m'
  subst n'
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hz
  let Af := inducedBlockMap (B := D) (π := P₀) (π' := Q₀) A 0 f
  change zeroTwistPairProductEquiv F Q Af = _
  refine (inducedBlockMap_zero_factorEquiv T D A P Q f).trans ?_
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let a := inducingMapsUnderFactorEquiv (π := P₀) (π' := Q₀)
    (ρ := pairFamily π₁ π₂) T D A P
    (coarseStagesPairFactorsRank F (rfl : m = m) (rfl : n = n)
      (σ₁ := σ₁) (σ₂ := σ₂) hD (HEq.rfl) (HEq.rfl) (HEq.rfl) Q)
  have he := twoBlockEval_inducedMapRank F rfl rfl
    (π₁ := π₁) (π₂ := π₂) (σ₁ := σ₁) (σ₂ := σ₂) (a 0) (a 1)
    (zeroTwistPairProductEquiv F P f) g
  have hg : (reindex (R := F.Carrier) (finCongr
      (rfl : m + 1 + (n + 1) = m + 1 + (n + 1)))).symm g = g := by
    rw [reindex_finCongr_rfl, MulEquiv.refl_symm, MulEquiv.refl_apply]
  have he' := he.trans (congrArg (fun x =>
    pairIntertwiningMap (Nat.add_one_pos m) (Nat.add_one_pos n) (a 0) (a 1)
      (twoBlockEval F m n π₁ π₂ (zeroTwistPairProductEquiv F P f) x)) hg)
  refine Eq.trans ?_ he'.symm
  unfold pairIntertwiningMap
  change PiTensorProduct.map _ _ = PiTensorProduct.map _ _
  congr 2
  funext i
  fin_cases i <;> rfl

end Langlands.Shahidi
