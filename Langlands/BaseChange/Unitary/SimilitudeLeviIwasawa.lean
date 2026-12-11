import Langlands.BaseChange.Unitary.SimilitudeIwasawa
import Langlands.Group.GL.BlockLeviPart

/-!
# Iwasawa decomposition of the standard Levi subgroups of the similitude group

Let `L` be a standard Levi subgroup of the similitude group of `SimilitudeModel`, block
diagonal in each component, and let `l ∈ L`. The Iwasawa decomposition of the whole group
gives `k` in the hyperspecial level with `l k` upper triangular. In each component `k = l⁻¹ (l k)`
is block upper triangular, and its block diagonal part `k_L` is again integral with integral
inverse. Since the blocks at the conjugate component are the reversed blocks, taking block
diagonal parts commutes with the inverse adjoint, so `k_L` satisfies the similitude equation
with the multiplier of `k`. Hence `k_L` lies in the hyperspecial level and in `L`, and `l k_L`
is upper triangular (`SimilitudeModel.exists_mul_mem_B_of_mem_standardLevi`). It follows that
the quotient of `L` by its upper triangular Borel subgroup is compact.
-/

noncomputable section

set_option autoImplicit false

open Matrix

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open Langlands.GeneralLinear Langlands.Shimura

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Left multiplication by the scalar matrix of a unit of the coefficient ring multiplies
every entry by its image in the coefficient field. -/
theorem scalarUnits_mul_entry (μ : Sˣ) (x : ∀ w, GeneralLinear n (C.unitary.B w))
    (w : C.unitary.W) (i j : Fin n) :
    ((MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ) * x) w).val i j =
      C.scalar (μ : S) w * (x w).val i j := by
  change (C.scalarMatrix (μ : S) w * (x w).val) i j = _
  rw [Matrix.mul_apply, Fintype.sum_eq_single i]
  · rw [C.scalarMatrix_apply, ite_eq_left rfl]
  · intro t ht
    rw [C.scalarMatrix_apply, ite_eq_right (Ne.symm ht), zero_mul]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- **Iwasawa decomposition of a standard Levi subgroup**: every element of the Levi becomes
an element of the upper triangular Borel subgroup after right multiplication by an element of
the hyperspecial level lying in the Levi. -/
theorem exists_mul_mem_B_of_mem_standardLevi (P : StandardLeviShape C.unitary) {l : C.G}
    (hl : l ∈ C.standardLevi P) :
    ∃ k ∈ C.K.subgroup, k ∈ C.standardLevi P ∧ l * k ∈ C.B := by
  obtain ⟨k, hk, hb⟩ := C.exists_mul_mem_B l
  set y := C.toPi k with hy_def
  have hlw (w : C.unitary.W) : C.toPi l w ∈ (P.blocks w).leviSubgroup (C.unitary.B w) :=
    (C.mem_standardLevi_iff P l).mp hl w
  have hbw (w : C.unitary.W) :
      C.toPi (l * k) w ∈ upperTriangularSubgroup n (C.unitary.B w) :=
    (Subgroup.mem_pi _).mp ((C.mem_B_iff_toPi _).mp hb) w trivial
  have hyw (w : C.unitary.W) : y w ∈ (P.blocks w).parabolic (C.unitary.B w) := by
    have he : y w = (C.toPi l w)⁻¹ * C.toPi (l * k) w := by
      rw [map_mul, Pi.mul_apply, inv_mul_cancel_left]
    rw [he]
    exact mul_mem (inv_mem ((P.blocks w).leviSubgroup_le_parabolic _ (hlw w)))
      ((P.blocks w).upperTriangularSubgroup_le_parabolic _ (hbw w))
  let m : ∀ w, GeneralLinear n (C.unitary.B w) := fun w =>
    (P.blocks w).leviPart _ ⟨y w, hyw w⟩
  have hm (w : C.unitary.W) (i j : Fin n) : (m w).val i j =
      if (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j then (y w).val i j
      else 0 :=
    (P.blocks w).leviPart_apply _ _ i j
  have hminv (w : C.unitary.W) (i j : Fin n) : ((m w)⁻¹).val i j =
      if (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j then
        ((y w)⁻¹).val i j else 0 := by
    have he : (m w)⁻¹ = (P.blocks w).leviPart _ (⟨y w, hyw w⟩⁻¹) := (map_inv _ _).symm
    rw [he]
    exact (P.blocks w).leviPart_apply _ _ i j
  have hrevb (w : C.unitary.W) (x z : Fin n) :
      (P.blocks (C.unitary.bar w)).coordinateBlock x.rev =
          (P.blocks (C.unitary.bar w)).coordinateBlock z.rev ↔
        (P.blocks w).coordinateBlock x = (P.blocks w).coordinateBlock z := by
    rw [P.reverseBlocks w]
    exact (P.blocks w).coordinateBlock_reverse_rev_eq_iff x z
  have hτy := C.twistPi_toPi k
  have hτ : C.twistPi m =
      MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier k)⁻¹) *
        m := by
    funext w
    apply Units.ext
    ext i j
    have hyij : (C.twistPi y w).val i j =
        ((MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R)
          (C.multiplier k)⁻¹) * y) w).val i j := by
      rw [hτy]
    rw [twistPi_entry, C.scalarUnits_mul_entry] at hyij
    rw [twistPi_entry, C.scalarUnits_mul_entry, hminv, hm]
    by_cases hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
    · rw [ite_eq_left ((hrevb w j i).mpr hij.symm), ite_eq_left hij]
      exact hyij
    · rw [ite_eq_right (fun h => hij ((hrevb w j i).mp h).symm), ite_eq_right hij, map_zero,
        mul_zero]
  let kL : C.G := ⟨(MulEquiv.piUnits.symm m, C.multiplier k), C.mem_similitudes_of_twistPi hτ⟩
  have hkL : C.toPi kL = m := MulEquiv.apply_symm_apply MulEquiv.piUnits m
  have hkK : kL ∈ C.K.subgroup := by
    have hk1 : (C.matrixUnit k : C.unitary.R) ∈ C.unitary.order := hk.1
    have hk2 : (((C.matrixUnit k)⁻¹ : C.H) : C.unitary.R) ∈ C.unitary.order := hk.2
    refine ⟨fun w i j => ?_, fun w i j => ?_⟩
    · change (m w).val i j ∈ _
      rw [hm]
      split_ifs
      · exact hk1 w i j
      · exact zero_mem _
    · change ((m w)⁻¹).val i j ∈ _
      rw [hminv]
      split_ifs
      · exact hk2 w i j
      · exact zero_mem _
  have hkLevi : kL ∈ C.standardLevi P := by
    rw [C.mem_standardLevi_iff]
    intro w
    exact (P.blocks w).leviPart_mem_leviSubgroup _ ⟨y w, hyw w⟩
  have hlkB : l * kL ∈ C.B := by
    rw [C.mem_B_iff_toPi]
    refine (Subgroup.mem_pi _).mpr fun w _ => ?_
    have hb0 := hbw w
    rw [mem_upperTriangularSubgroup_iff] at hb0 ⊢
    intro i j hji
    have hb1 := hb0 i j hji
    rw [map_mul, hkL, Pi.mul_apply]
    have hl0 (t : Fin n)
        (ht : (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock t) :
        (C.toPi l w).val i t = 0 :=
      (C.mem_standardLevi_iff_entry P l).mp hl w i t ht
    change ((C.toPi l w).val * (m w).val) i j = 0
    rw [Matrix.mul_apply]
    by_cases hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
    · have hterm (t : Fin n) :
          (C.toPi l w).val i t * (m w).val t j = (C.toPi l w).val i t * (y w).val t j := by
        by_cases hit : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock t
        · rw [hm, ite_eq_left (hit.symm.trans hij)]
        · rw [hl0 t hit, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun t _ => hterm t, ← Matrix.mul_apply]
      have hprod : (C.toPi (l * k) w).val = (C.toPi l w).val * (y w).val := by
        rw [map_mul]
        rfl
      rw [← hprod]
      exact hb1
    · refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hit : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock t
      · rw [hm, ite_eq_right (fun htj => hij (hit.trans htj)), mul_zero]
      · rw [hl0 t hit, zero_mul]
  exact ⟨kL, hkK, hkLevi, hlkB⟩

/-- A standard Levi subgroup is the product of its upper triangular Borel subgroup and its
intersection with the compact hyperspecial level. -/
theorem hasCompactCosetCover_standardLevi (P : StandardLeviShape C.unitary) :
    Induction.HasCompactCosetCover (C.standardLeviPrincipalSeriesBorel P).borel.P := by
  refine ⟨Subtype.val ⁻¹' (C.K.subgroup : Set C.G), ?_, fun l => ?_⟩
  · exact (C.isClosed_standardLevi P).isClosedEmbedding_subtypeVal.isCompact_preimage
      C.K.isCompact
  · obtain ⟨k, hk, hkL, hb⟩ := C.exists_mul_mem_B_of_mem_standardLevi P l.property
    let k' : C.standardLevi P := ⟨k, hkL⟩
    refine ⟨l * k', ?_, k'⁻¹, ?_, by rw [mul_inv_cancel_right]⟩
    · change (l : C.G) * k ∈ C.B
      exact hb
    · change k⁻¹ ∈ C.K.subgroup
      exact inv_mem hk

/-- The quotient of a standard Levi subgroup by its upper triangular Borel subgroup is
compact. -/
theorem compactSpace_leftQuotient_standardLevi (P : StandardLeviShape C.unitary) :
    CompactSpace (Induction.LeftQuotient (C.standardLeviPrincipalSeriesBorel P).borel.P) :=
  Induction.compactSpace_of_hasCompactCosetCover (C.hasCompactCosetCover_standardLevi P)

end Langlands.BaseChange.Unitary.SimilitudeModel
