import Langlands.BaseChange.Unitary.SimilitudeRegularLevel
import Langlands.BaseChange.Unitary.SimilitudeClosedStandardLevi

/-! # Regular elementary levels for standard Levi subgroups of unitary similitude groups -/

noncomputable section

set_option autoImplicit false

open Topology
open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.GeneralLinear.BlockShape

variable {E : Type*} [Field E] {m : ℕ} (B : BlockShape m)

/-- The diagonal entries equal to `a` on the block `b` and to `1` elsewhere. -/
def blockIndicatorScalar (a : Eˣ) (b : Fin B.length) : Fin m → Eˣ :=
  fun x => if B.coordinateBlock x = b then a else 1

/-- Conjugation by a block scalar matrix fixes the block-diagonal matrices. -/
theorem blockIndicatorScalar_conj_eq_of_mem_leviSubgroup (a : Eˣ) (b : Fin B.length)
    {g : GeneralLinear m E} (hg : g ∈ B.leviSubgroup E) :
    Iwasawa.diagonalUnits (B.blockIndicatorScalar a b) * g *
      (Iwasawa.diagonalUnits (B.blockIndicatorScalar a b))⁻¹ = g := by
  ext x z
  rw [Jacquet.diagonalUnits_conj_apply]
  by_cases h : B.coordinateBlock x = B.coordinateBlock z
  · have hμ : B.blockIndicatorScalar a b x = B.blockIndicatorScalar a b z := by
      simp only [blockIndicatorScalar, h]
    rw [hμ, mul_comm ((B.blockIndicatorScalar a b z : Eˣ) : E), mul_assoc, Units.mul_inv, mul_one]
  · rw [B.apply_eq_zero_of_mem_leviSubgroup hg h, mul_zero, zero_mul]

/-- A matrix fixed by conjugation with every block scalar matrix for `a ≠ 1` vanishes off the
diagonal blocks. -/
theorem apply_eq_zero_of_blockIndicatorScalar_conj_eq {a : Eˣ} (ha : a ≠ 1) {y : GeneralLinear m E}
    (hy : ∀ b, Iwasawa.diagonalUnits (B.blockIndicatorScalar a b) * y *
      (Iwasawa.diagonalUnits (B.blockIndicatorScalar a b))⁻¹ = y)
    {x z : Fin m} (hxz : B.coordinateBlock x ≠ B.coordinateBlock z) : y x z = 0 := by
  have h := congrArg (fun g : GeneralLinear m E => (g : Matrix (Fin m) (Fin m) E) x z)
    (hy (B.coordinateBlock x))
  rw [Jacquet.diagonalUnits_conj_apply] at h
  simp only [blockIndicatorScalar, Ne.symm hxz, ↓reduceIte, inv_one, Units.val_one,
    mul_one] at h
  have h2 : ((a : E) - 1) * y x z = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (Units.val_eq_one.mp (sub_eq_zero.mp h3)) ha
  · exact h3

/-- Conjugation by an invertible diagonal matrix preserves the lower unitriangular group. -/
theorem diagonalUnits_conj_mem_lowerUnipotent (μ : Fin m → Eˣ) {y : GeneralLinear m E}
    (hy : y ∈ GeneralLinear.lowerUnipotent m E) :
    Iwasawa.diagonalUnits μ * y * (Iwasawa.diagonalUnits μ)⁻¹ ∈
      GeneralLinear.lowerUnipotent m E := by
  rw [GeneralLinear.mem_lowerUnipotent_iff] at hy ⊢
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Jacquet.diagonalUnits_conj_apply, hy.1 i j hij, mul_zero, zero_mul]
  · rw [Jacquet.diagonalUnits_conj_apply, hy.2 i, mul_one, Units.mul_inv]

/-- Conjugation by an invertible diagonal matrix preserves the upper unitriangular group. -/
theorem diagonalUnits_conj_mem_upperUnipotent (μ : Fin m → Eˣ) {y : GeneralLinear m E}
    (hy : y ∈ GeneralLinear.upperUnipotent m E) :
    Iwasawa.diagonalUnits μ * y * (Iwasawa.diagonalUnits μ)⁻¹ ∈
      GeneralLinear.upperUnipotent m E := by
  rw [GeneralLinear.mem_upperUnipotent_iff] at hy ⊢
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Jacquet.diagonalUnits_conj_apply, hy.1 i j hij, mul_zero, zero_mul]
  · rw [Jacquet.diagonalUnits_conj_apply, hy.2 i, mul_one, Units.mul_inv]

/-- The lower unitriangular and upper unitriangular factors of a block-diagonal matrix are
block diagonal. -/
theorem factor_mem_leviSubgroup {a : Eˣ} (ha : a ≠ 1) {g l d u : GeneralLinear m E}
    (hg : g ∈ B.leviSubgroup E) (hl : l ∈ GeneralLinear.lowerUnipotent m E)
    (hd : d ∈ (BlockShape.singletons m).leviSubgroup E)
    (hu : u ∈ GeneralLinear.upperUnipotent m E) (h : g = l * d * u) :
    l ∈ B.leviSubgroup E ∧ u ∈ B.leviSubgroup E := by
  have key : ∀ b, Iwasawa.diagonalUnits (B.blockIndicatorScalar a b) * l *
        (Iwasawa.diagonalUnits (B.blockIndicatorScalar a b))⁻¹ = l ∧
      Iwasawa.diagonalUnits (B.blockIndicatorScalar a b) * u *
        (Iwasawa.diagonalUnits (B.blockIndicatorScalar a b))⁻¹ = u := by
    intro b
    set D := Iwasawa.diagonalUnits (B.blockIndicatorScalar a b)
    have hdiag : D * d * D⁻¹ ∈ (BlockShape.singletons m).leviSubgroup E := by
      rw [Langlands.BaseChange.Unitary.SimilitudeModel.mem_singletonsLevi_iff] at hd ⊢
      intro i j hij
      change ((D * d * D⁻¹ : GeneralLinear m E) : Matrix (Fin m) (Fin m) E) i j = 0
      rw [Jacquet.diagonalUnits_conj_apply, show (d : Matrix (Fin m) (Fin m) E) i j = 0 from
        hd hij, mul_zero, zero_mul]
    have hfac : (D * l * D⁻¹) * (D * d * D⁻¹) * (D * u * D⁻¹) = l * d * u := by
      rw [← h, ← B.blockIndicatorScalar_conj_eq_of_mem_leviSubgroup a b hg, h]
      group
      rfl
    obtain ⟨h1, -, h3⟩ := Langlands.BaseChange.Unitary.SimilitudeModel.singletons_factor_unique
      (diagonalUnits_conj_mem_lowerUnipotent _ hl) hl hdiag hd
      (diagonalUnits_conj_mem_upperUnipotent _ hu) hu hfac
    exact ⟨h1, h3⟩
  exact ⟨B.mem_leviSubgroup_of_apply_eq_zero fun x z hxz =>
      B.apply_eq_zero_of_blockIndicatorScalar_conj_eq ha (fun b => (key b).1) hxz,
    B.mem_leviSubgroup_of_apply_eq_zero fun x z hxz =>
      B.apply_eq_zero_of_blockIndicatorScalar_conj_eq ha (fun b => (key b).2) hxz⟩

end Langlands.GeneralLinear.BlockShape

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear (BlockShape)

variable {S : Type*} [CommRing S] [TopologicalSpace S] {r : ℕ} (C : SimilitudeModel S (r + 1))

/-- Two positions of a coefficient factor lie in the same block of a standard Levi shape. -/
def leviEntries (P : StandardLeviShape C.unitary) (w : C.unitary.W) (i j : Fin (r + 1)) : Prop :=
  (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j

theorem leviEntries_symm (P : StandardLeviShape C.unitary) :
    ∀ w i j, C.leviEntries P w i j → C.leviEntries P w j i :=
  fun _ _ _ h => h.symm

theorem component_mem_leviSubgroup (P : StandardLeviShape C.unitary) {g : C.G}
    (hg : g ∈ C.standardLevi P) (w : C.unitary.W) :
    C.component w g ∈ (P.blocks w).leviSubgroup (C.unitary.B w) :=
  (C.mem_standardLevi_iff P g).mp hg w

theorem mem_standardLevi_of_component (P : StandardLeviShape C.unitary) {g : C.G}
    (hg : ∀ w, C.component w g ∈ (P.blocks w).leviSubgroup (C.unitary.B w)) :
    g ∈ C.standardLevi P :=
  (C.mem_standardLevi_iff P g).mpr hg

/-- Off-diagonal entries of a standard Levi vanish outside its blocks. -/
theorem isEntrySupported_standardLevi (P : StandardLeviShape C.unitary) :
    C.IsEntrySupported (C.standardLevi P).subtype (C.leviEntries P) :=
  fun y w _ _ _ hij => (P.blocks w).apply_eq_zero_of_mem_leviSubgroup
    (C.component_mem_leviSubgroup P y.property w) hij

/-- The lower unitriangular, diagonal and upper unitriangular factors of an element of a
standard Levi lie in that Levi. -/
theorem isFactorClosed_standardLevi (P : StandardLeviShape C.unitary) :
    C.IsFactorClosed (C.standardLevi P).subtype := by
  intro y l d u hl hd hu he
  have hmem : ∀ w, C.component w l ∈ (P.blocks w).leviSubgroup (C.unitary.B w) ∧
      C.component w u ∈ (P.blocks w).leviSubgroup (C.unitary.B w) := by
    intro w
    obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement (C.unitary.B w)
    have hϖ1 : ϖ ≠ 1 := by
      rintro rfl
      have h1 := hϖ.1
      simp at h1
    refine (P.blocks w).factor_mem_leviSubgroup hϖ1
      (C.component_mem_leviSubgroup P y.property w) (C.component_mem_lowerUnipotent hl w)
      ((mem_singletonsLevi_iff _).mpr (C.component_isDiag hd w))
      (C.component_mem_upperUnipotent hu w) ?_
    rw [← map_mul, ← map_mul]
    exact congrArg (C.component w) he
  exact ⟨⟨⟨l, C.mem_standardLevi_of_component P fun w => (hmem w).1⟩, rfl⟩,
    ⟨⟨d, C.torus_le_standardLevi P hd⟩, rfl⟩,
    ⟨⟨u, C.mem_standardLevi_of_component P fun w => (hmem w).2⟩, rfl⟩⟩

theorem isClosedEmbedding_standardLevi_subtype [IsTopologicalRing S] [T2Space S]
    (P : StandardLeviShape C.unitary) :
    IsClosedEmbedding (C.standardLevi P).subtype :=
  ⟨IsEmbedding.subtypeVal, by simpa using C.isClosed_standardLevi P⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- A standard Levi: its regular level satisfies the hypotheses of the elementary trace formula
for a diagonal element whose diagonal valuations strictly increase inside every block of every
coefficient factor. -/
theorem isElementaryTraceLevel_standardLevi [IsTopologicalRing S] [T2Space S]
    (P : StandardLeviShape C.unitary) (K : CompactOpenLevel (C.standardLevi P))
    (hK : K.subgroup = C.K.subgroup.comap (C.standardLevi P).subtype)
    {t : C.standardLevi P} (ht : t.val ∈ C.T) (hreg : C.IsRegularFor (C.leviEntries P) t.val) :
    Jacquet.IsElementaryTraceLevel K
      (C.regularCompactOpenLevel (C.isClosedEmbedding_standardLevi_subtype P))
      (C.N.comap (C.standardLevi P).subtype) (C.T.comap (C.standardLevi P).subtype)
      (C.oppositeRadical.comap (C.standardLevi P).subtype) t 1 :=
  C.isElementaryTraceLevel (C.isClosedEmbedding_standardLevi_subtype P)
    (C.isEntrySupported_standardLevi P) (C.leviEntries_symm P)
    (C.isFactorClosed_standardLevi P) K hK ht hreg

end Langlands.BaseChange.Unitary.SimilitudeModel
