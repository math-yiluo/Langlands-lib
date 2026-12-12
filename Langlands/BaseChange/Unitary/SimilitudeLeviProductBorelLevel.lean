import Langlands.BaseChange.Unitary.SimilitudeLeviProductBorel
import Langlands.BaseChange.Unitary.SimilitudeLeviProductLevel
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Haar
import Langlands.Group.GL.ParabolicQuotient

/-! # Compact open levels in similitude Levi Borel coordinates -/

noncomputable section

set_option autoImplicit false

open Set Topology Langlands.GeneralLinear Langlands.Shimura

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel S n)

private theorem coe_coefficientIntegers :
    (C.coefficientIntegers : Set C.M) =
      Set.univ.pi (fun i => (C.unitary.localData i).Integers) :=
  Set.ext fun _ => Set.mem_univ_pi.symm

theorem isCompact_coefficientIntegers : IsCompact (C.coefficientIntegers : Set C.M) := by
  rw [coe_coefficientIntegers]
  exact isCompact_univ_pi (fun i => (C.unitary.localData i).isCompact_integers)

theorem isOpen_coefficientIntegers : IsOpen (C.coefficientIntegers : Set C.M) := by
  rw [coe_coefficientIntegers]
  exact isOpen_set_pi Set.finite_univ (fun i _ => (C.unitary.localData i).isOpen_integers)

/-- The integral matrices and their integral inverses in a leading linear factor. -/
def linearBlockLevel (k : ℕ) : CompactOpenLevel (GeneralLinear k C.M) where
  openSubgroup := GeneralLinearGroup.integralOpenSubgroup _ C.coefficientIntegers
    C.isOpen_coefficientIntegers
  isCompact := GeneralLinearGroup.isCompact_integralOpenSubgroup _ _
    C.isOpen_coefficientIntegers C.isCompact_coefficientIntegers

/-- The integral diagonal group of a leading linear factor. -/
def diagonalBlockLevel (k : ℕ) : CompactOpenLevel (C.diagonalBlock k) :=
  levelOfClosedSubgroup (C.linearBlockLevel k) _ ((BlockShape.singletons k).isClosed_leviSubgroup C.M)

/-- The integral upper unitriangular group of a leading linear factor. -/
def upperUnipotentBlockLevel (k : ℕ) : CompactOpenLevel (upperUnipotent k C.M) :=
  levelOfClosedSubgroup (C.linearBlockLevel k) _ (UpperUnipotent.isClosed (n := k) (R := C.M))

/-- The compact open level of integral multiplier units. -/
def multiplierLevel [T1Space S] [ContinuousMul S]
    (O : Subring S) (ho : IsOpen (O : Set S)) (hc : IsCompact (O : Set S)) :
    CompactOpenLevel Sˣ where
  openSubgroup := ⟨O.toSubmonoid.units, Submonoid.isOpen_units ho⟩
  isCompact := Submonoid.units_isCompact hc

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
  (B : BlockShape n) (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B)
  (hB : B.reverse = B)

/-- With a middle block, integral torus points correspond to the product of the
integral diagonal groups and the smaller integral similitude torus. -/
theorem mem_torusLevel_iff_productMiddle (O : Subring S)
    (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) (i : MiddleBlock B) [NeZero (B.size i.val)]
    (t : C.T) :
    let x := C.leviTorusEquivMiddle B P hP hB i t
    t ∈ C.torusLevel.subgroup ↔
      (∀ j : LeadingBlock B, x.1 j ∈ (C.diagonalBlockLevel (B.size j.val)).subgroup) ∧
      x.2 ∈ (C.antidiagonalRank (B.size i.val)).torusLevel.subgroup :=
  C.mem_leviLevel_iff_product_middle B P hP hB O hO
    ⟨t.val, C.torus_le_standardLevi P t.property⟩ i

/-- With no middle block, the last integral torus factor consists of the integral multiplier units. -/
theorem mem_torusLevel_iff_productMultiplier (O : Subring S)
    (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) (h : IsEmpty (MiddleBlock B)) (t : C.T) :
    let x := C.leviTorusEquivMultiplier B P hP hB h t
    t ∈ C.torusLevel.subgroup ↔
      (∀ j : LeadingBlock B, x.1 j ∈ (C.diagonalBlockLevel (B.size j.val)).subgroup) ∧
      x.2.val ∈ O.toSubmonoid.units :=
  C.mem_leviLevel_iff_product_multiplier B P hP hB O hO
    ⟨t.val, C.torus_le_standardLevi P t.property⟩ h

/-- The integral points of the Borel radical in the middle-block case split into
the integral linear radicals and the smaller integral similitude radical. -/
theorem mem_leviBorelRadicalLevel_iff_productMiddle (O : Subring S)
    (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) (i : MiddleBlock B) [NeZero (B.size i.val)]
    (u : C.leviBorelRadical P) :
    let x := C.leviRadicalEquivMiddle B P hP hB i u
    u ∈ (C.leviBorelRadicalLevel P).subgroup ↔
      (∀ j : LeadingBlock B, x.1 j ∈ (C.upperUnipotentBlockLevel (B.size j.val)).subgroup) ∧
      x.2 ∈ (C.antidiagonalRank (B.size i.val)).radicalLevel.subgroup :=
  C.mem_leviLevel_iff_product_middle B P hP hB O hO ⟨u.val, u.property.2⟩ i

/-- In the absence of a middle block the integral Borel radical has only the
integral linear radicals, with trivial multiplier. -/
theorem mem_leviBorelRadicalLevel_iff_productMultiplier (O : Subring S)
    (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) (h : IsEmpty (MiddleBlock B))
    (u : C.leviBorelRadical P) :
    let x := C.leviRadicalEquivMultiplier B P hP hB (NeZero.pos n) h u
    u ∈ (C.leviBorelRadicalLevel P).subgroup ↔
      ∀ j : LeadingBlock B, x.1 j ∈ (C.upperUnipotentBlockLevel (B.size j.val)).subgroup := by
  dsimp only
  refine (C.mem_leviLevel_iff_product_multiplier B P hP hB O hO
    ⟨u.val, u.property.2⟩ h).trans (and_iff_left ?_)
  change C.multiplier u.val ∈ O.toSubmonoid.units
  rw [C.multiplier_eq_one_of_mem_N_of_pos (NeZero.pos n) u.property.1]
  exact one_mem _

end Langlands.BaseChange.Unitary.SimilitudeModel
