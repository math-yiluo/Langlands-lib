import Langlands.BaseChange.Unitary.SimilitudeElementaryCoefficientLevels
import Langlands.Representation.Jacquet.ContractingDoubleCoset

/-! # Iwahori filtrations for strict diagonal similitudes -/

noncomputable section

set_option autoImplicit false

open Filter Langlands.GeneralLinear Langlands.Jacquet Langlands.Shimura Topology

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {d : ℕ} (C : SimilitudeModel S (d + 1))

/-- Diagonal reduction defines a compact open subgroup of the hyperspecial. -/
def diagonalLevel : CompactOpenLevel C.G where
  openSubgroup := ⟨C.diagonalCongruence, C.isOpen_diagonalCongruence⟩
  isCompact :=
    C.K.isCompact.of_isClosed_subset (C.diagonalCongruence.isClosed_of_isOpen
      C.isOpen_diagonalCongruence) C.diagonalCongruence_le_K

/-- The first principal congruence defines a compact open subgroup. -/
def firstPrincipalLevel : CompactOpenLevel C.G where
  openSubgroup := ⟨C.productPrincipalLevel 1, C.isOpen_productPrincipalLevel 1⟩
  isCompact :=
    C.diagonalLevel.isCompact.of_isClosed_subset
      ((C.productPrincipalLevel 1).isClosed_of_isOpen (C.isOpen_productPrincipalLevel 1))
      C.principalLevel_one_le_diagonalCongruence

omit [IsTopologicalRing S] [T2Space S] in
/-- The diagonal torus normalizes the upper radical. -/
theorem torus_le_normalizer_upper : C.T ≤ Subgroup.normalizer (C.N : Set C.G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro t ht x hx
  rw [C.mem_N_iff_toPi_mem_piUpper, Subgroup.mem_pi] at hx ⊢
  intro w hw
  have ht' := (mem_singletonLevi_iff_isDiag _).2 ((C.mem_T_iff_toPi _).1 ht w)
  have hn := (BlockShape.singletons (d + 1)).leviSubgroup_le_normalizer_unipotentSubgroup
    (C.unitary.B w) ht'
  rw [BlockShape.singletons_unipotentSubgroup] at hn
  simpa only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] using
    (Subgroup.mem_normalizer_iff.1 hn (C.toPi x w)).1 (hx w hw)

omit [IsTopologicalRing S] [T2Space S] in
/-- The diagonal torus normalizes the lower radical. -/
theorem torus_le_normalizer_lower :
    C.T ≤ Subgroup.normalizer (C.oppositeRadical : Set C.G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro t ht x hx
  rw [C.mem_oppositeRadical_iff_toPi, Subgroup.mem_pi] at hx ⊢
  intro w hw
  have ht' := (mem_singletonLevi_iff_isDiag _).2 ((C.mem_T_iff_toPi _).1 ht w)
  have hn := (BlockShape.singletons (d + 1)).leviSubgroup_le_normalizer_oppositeUnipotentSubgroup
    (C.unitary.B w) ht'
  rw [singleton_opposite_eq_lower] at hn
  simpa only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] using
    (Subgroup.mem_normalizer_iff.1 hn (C.toPi x w)).1 (hx w hw)

variable {π : Sˣ} (p : C.PositiveElementaryParameter π)
  (hπ : ∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1)
  (hp : ∀ w, StrictAnti (p.weight w))

/-- The diagonal reduction and the principal levels form the contracting
filtration for a strict weight and a level-preserving cyclic action. -/
def elementaryStrictFiltration (σ : MulAut C.G)
    (hσ : ∀ j x, σ x ∈ C.diagonalFiltration j ↔ x ∈ C.diagonalFiltration j)
    (hbar : ∀ x, σ x ∈ C.oppositeRadical ↔ x ∈ C.oppositeRadical) :
    StrictIwahoriFiltration C.diagonalCongruence C.N C.T C.oppositeRadical p.t.val σ where
  level := C.diagonalFiltration
  level_zero := rfl
  level_le j := by
    cases j with
    | zero => exact le_rfl
    | succ j =>
      exact (C.productPrincipalLevel_antitone (Nat.succ_pos j)).trans C.principalLevel_one_le_diagonalCongruence
  normalizes j := by
    cases j with
    | zero => exact Subgroup.le_normalizer
    | succ j => exact C.diagonalCongruence_le_K.trans (C.K_le_normalizer_principalLevel (j + 1))
  stable := hσ
  cofinal U hU := by
    obtain ⟨a, ha, hsub⟩ := C.exists_pos_principalLevel_subset hU
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨j + 1, hsub⟩
  factor j _ := C.exists_diagonalFiltration_factors j
  upper j x hx := by
    cases j with
    | zero =>
      change x ∈ C.diagonalCongruence ⊓ C.N at hx
      rw [C.diagonalCongruence_inf_upper] at hx
      exact C.productPrincipalLevel_antitone (by decide : 1 ≤ 2)
        (C.elementary_upper_mem_principalLevel_succ p hπ hp hx)
    | succ j => exact C.elementary_upper_mem_principalLevel_succ p hπ hp hx
  lower j x hx := by
    have hx' : σ.symm x ∈ C.diagonalFiltration j ⊓ C.oppositeRadical := by
      refine ⟨(hσ j _).1 ?_, (hbar _).1 ?_⟩
      · rw [σ.apply_symm_apply]
        exact hx.1
      · rw [σ.apply_symm_apply]
        exact hx.2
    cases j with
    | zero =>
      change σ.symm x ∈ C.diagonalCongruence ⊓ C.oppositeRadical at hx'
      rw [C.diagonalCongruence_inf_lower] at hx'
      exact C.productPrincipalLevel_antitone (by decide : 1 ≤ 2)
        (C.elementary_lower_mem_principalLevel_succ p hπ hp hx')
    | succ j => exact C.elementary_lower_mem_principalLevel_succ p hπ hp hx'

include hπ hp in
/-- The untwisted filtration and the strict torus element give ordinary Iwahori contraction. -/
theorem elementary_isIwahoriContraction :
    IsIwahoriContraction C.diagonalLevel.openSubgroup C.N C.T C.oppositeRadical p.t.val := by
  let H := C.elementaryStrictFiltration p hπ hp (1 : MulAut C.G) (fun _ _ => Iff.rfl)
    (fun _ => Iff.rfl)
  let t := p.t.val
  have hlower (j : ℕ) {l : C.G} (hl : l ∈ H.level j ⊓ C.oppositeRadical) :
      t⁻¹ * l * t ∈ H.level (j + 1) ⊓ C.oppositeRadical := by
    refine ⟨H.lower j l hl, ?_⟩
    change p.t.val⁻¹ * l * p.t.val ∈ C.oppositeRadical
    simpa only [inv_inv] using
      (Subgroup.mem_normalizer_iff.1 (C.torus_le_normalizer_lower (C.T.inv_mem p.t.property)) l).1 hl.2
  refine ⟨p.t.property, fun x hx => C.exists_diagonalFiltration_factors 0 (g := x) hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨H.level_le 1 (H.upper 0 x hx),
      (Subgroup.mem_normalizer_iff.1 (C.torus_le_normalizer_upper p.t.property) x).1 hx.2⟩
  · intro m hm
    have hc := C.torus_commute p.t ⟨m, hm.2⟩
    change Commute t m at hc
    rwa [mul_assoc, ← hc.eq, inv_mul_cancel_left]
  · intro l hl
    have hh := hlower 0 hl
    exact ⟨H.level_le 1 hh.1, hh.2⟩
  · intro x hx
    have he := (C.tendsto_elementary_upper_conj_pow p hπ hp hx).eventually
      (C.diagonalLevel.openSubgroup.mem_nhds_one)
    exact he.exists
  · intro L
    obtain ⟨j, hj⟩ := H.cofinal L L.mem_nhds_one
    refine ⟨j, fun l hl => hj ?_⟩
    have hn (s : ℕ) : (t ^ s)⁻¹ * l * t ^ s ∈ H.level s ⊓ C.oppositeRadical := by
      induction s with
      | zero =>
        rw [H.level_zero, pow_zero, inv_one, one_mul, mul_one]
        exact hl
      | succ s ih =>
        convert hlower s ih using 1
        group
    exact (hn j).1

include hπ hp in
/-- Diagonal reduction provides the Iwahori subgroup inside the saturation
level, while retaining the whole hyperspecial torus intersection. -/
theorem hasElementaryIwahori_diagonal :
    HasElementaryIwahori C.K C.N C.T C.oppositeRadical p.t.val :=
  ⟨C.diagonalLevel, C.diagonalCongruence_le_K, C.diagonalCongruence_inf_torus,
    C.elementary_isIwahoriContraction p hπ hp⟩

end Langlands.BaseChange.Unitary.SimilitudeModel
