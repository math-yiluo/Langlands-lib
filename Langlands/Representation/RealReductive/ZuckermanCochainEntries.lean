import Langlands.Representation.RealReductive.ZuckermanCohomologyRanks
import Langlands.Representation.RealReductive.ZuckermanCochainWeights

/-! # Off-diagonal entries of the relative differential -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V I : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (t : LieSubalgebra ℂ L) {n : ℕ}
  [LinearOrder I] (b : Basis I ℂ (L ⧸ t.toSubmodule)) (a : I → L)
  (ha : ∀ i, t.toSubmodule.mkQ (a i) = b i)
  (α : I → t →ₗ[ℂ] ℂ) (hb : ∀ i (Y : t), quotientAd t Y (b i) = α i Y • b i)

/-- The increasing tuple of the chosen lifts of quotient basis vectors. -/
def slotTuple (a : I → L) (S : Set.powersetCard I n) (i : Fin n) : L :=
  a (S.val.orderEmbOfFin S.property i)

private def eraseSlot (S : Set.powersetCard I (n+1)) (j : Fin (n+1)) : Set.powersetCard I n :=
  ⟨S.val.erase (S.val.orderEmbOfFin S.property j), by
    have hc : S.val.card = n + 1 := S.property
    exact (Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S.val hc j)).trans (by omega)⟩

omit [LieRing L] [LieAlgebra ℂ L] in
private theorem tuple_remove (S : Set.powersetCard I (n+1)) (j : Fin (n+1)) :
    Fin.removeNth j (slotTuple a S) = slotTuple a (eraseSlot S j) := by
  let e := S.val.orderEmbOfFin S.property
  have he : (fun i => e (j.succAbove i)) =
      (eraseSlot S j).val.orderEmbOfFin (eraseSlot S j).property := by
    apply Finset.orderEmbOfFin_unique _ _ (e.strictMono.comp (Fin.strictMono_succAbove j))
    exact fun i => Finset.mem_erase.mpr ⟨e.injective.ne (j.succAbove_ne i),
      Finset.orderEmbOfFin_mem ..⟩
  exact funext fun i => congrArg a (congrFun he i)

include ha in
theorem quotientWedge_slotTuple (S : Set.powersetCard I n) :
    quotientWedge t n (slotTuple a S) = b.exteriorPower n S := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  change exteriorPower.ιMulti ℂ n (fun i => t.toSubmodule.mkQ (a (S.val.orderEmbOfFin S.property i))) = _
  simp only [ha]
  rfl

/-- A relative cochain supported on one exterior basis vector with coefficient `z`. -/
def slotCochain (S : Set.powersetCard I n) (z : V)
    (hz : z ∈ lieHomWeightSpace π (∑ i ∈ S.val, α i)) : relativeCochains π t n := by
  classical
  let F := ((b.exteriorPower n).coord S).smulRight z
  refine ⟨F.compAlternatingMap (quotientWedge t n), ?_⟩
  rw [relativeCochains_iff_basis π t n (b.exteriorPower n) (fun u => ∑ i ∈ u.val, α i)
    (exterior_basis_weight t n b α hb)]
  intro u
  simp only [F, LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split
  · rename_i h
    subst u
    simpa using hz
  · simp

/-- Evaluation on a tuple of lifts followed by a coefficient functional. -/
def slotEntry (S : Set.powersetCard I n) (ℓ : Dual ℂ V) : Dual ℂ (relativeCochains π t n) where
  toFun f := ℓ (f.val (slotTuple a S))
  map_add' _ _ := map_add ℓ _ _
  map_smul' _ _ := map_smul ℓ _ _

variable (S : Set.powersetCard I n) (z : V)
  (hz : z ∈ lieHomWeightSpace π (∑ i ∈ S.val, α i))

include ha in
theorem slotCochain_apply (U : Set.powersetCard I n) :
    (slotCochain π t b α hb S z hz).val (slotTuple a U) = if U = S then z else 0 := by
  change (b.exteriorPower n).coord S (quotientWedge t n (slotTuple a U)) • z = _
  rw [quotientWedge_slotTuple t b a ha]
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split <;> simp_all only [one_smul, zero_smul]

private theorem slotCochain_killed (ℓ : Dual ℂ V) (hl : ℓ z = 0) (x : Fin n → L) :
    ℓ ((slotCochain π t b α hb S z hz).val x) = 0 := by
  change ℓ ((b.exteriorPower n).coord S (quotientWedge t n x) • z) = 0
  rw [map_smul, hl, smul_zero]

include ha in
/-- Off the coefficient diagonal only the action terms survive. A nonzero entry
requires insertion of exactly one slot, with nonzero corresponding action entry. -/
theorem slotEntry_differential_ne_zero (U : Set.powersetCard I (n+1))
    (ℓ : Dual ℂ V) (hl : ℓ z = 0) :
    slotEntry π t a U ℓ (cochainDifferential π t n (slotCochain π t b α hb S z hz)) ≠ 0 ↔
      ∃ i, i ∉ S.val ∧ U.val = insert i S.val ∧ ℓ (π (a i) z) ≠ 0 := by
  let f := slotCochain π t b α hb S z hz
  let e := U.val.orderEmbOfFin U.property
  change ℓ ((cochainDifferential π t n f).val (slotTuple a U)) ≠ 0 ↔ _
  rw [cochainDifferential_apply, chevalleyEilenbergDifferential_apply, map_add]
  simp only [map_sum, map_zsmul, f, slotCochain_killed π t b α hb S z hz ℓ hl,
    smul_zero, Finset.sum_const_zero, add_zero, tuple_remove, slotCochain_apply π t b a ha α hb]
  constructor
  · intro hn
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    by_cases h : eraseSlot U j = S
    · have he : S.val = U.val.erase (e j) := congrArg Subtype.val h.symm
      refine ⟨e j, by rw [he]; exact Finset.notMem_erase _ _, ?_, ?_⟩
      · rw [he]
        exact (Finset.insert_erase (show e j ∈ U.val from Finset.orderEmbOfFin_mem ..)).symm
      · rw [ite_eq_left h] at hj
        exact fun h0 => hj (by rw [show slotTuple a U j = a (e j) from rfl, h0, smul_zero])
    · simp [h] at hj
  · rintro ⟨i, hi, he, hn⟩
    have hm : i ∈ Set.range e := by
      rw [show Set.range e = (U.val : Set I) from Finset.range_orderEmbOfFin ..]
      exact he.symm ▸ Finset.mem_insert_self ..
    obtain ⟨j, rfl⟩ := hm
    have hj : eraseSlot U j = S := by
      apply Subtype.ext
      change U.val.erase (e j) = S.val
      rw [he, Finset.erase_insert hi]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj, show slotTuple a U j = a (e j) from rfl, zsmul_eq_mul]
      exact mul_ne_zero (by simp) hn
    · intro k _ hkj
      have hk : eraseSlot U k ≠ S := by
        intro h
        apply hi
        rw [← h]
        exact Finset.mem_erase.mpr ⟨e.injective.ne hkj.symm, Finset.orderEmbOfFin_mem ..⟩
      simp [hk]
    · simp

end Langlands.RealReductive.Zuckerman
