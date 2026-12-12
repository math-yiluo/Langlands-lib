import Langlands.BaseChange.Unitary.SimilitudeLeviProductFibres
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Blocks
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.LeftQuotientProduct
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SphericalPi
import Batteries.Tactic.OpenPrivate

/-! # The torus and Borel radical in similitude Levi coordinates

Diagonal and upper unitriangular conditions are checked blockwise. The
opposite-block similitude equations make the conditions on the leading blocks
and the middle factor sufficient. -/

noncomputable section

set_option autoImplicit false

open Langlands.GeneralLinear Topology

open private diag_mem_levi from Langlands.BaseChange.Unitary.SimilitudeSatake
open private scalarMatrixUnits scalarMatrixUnits_entry inverseAdjointMatrix
  inverseAdjointMatrix_entry inverseAdjointOppositeBlock_entry
  mem_similitudes_iff_inverseAdjointMatrix from
  Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel S n) (B : BlockShape n)

private theorem strictMono_index (i : Fin B.length) : StrictMono (B.index i) := by
  intro a b hab
  change (B.index i a : ℕ) < (B.index i b : ℕ)
  rw [B.val_index, B.val_index]
  exact Nat.add_lt_add_left hab _

private theorem scalarMatrixUnits_mul_entry {k : ℕ} (μ : Sˣ) (g : GeneralLinear k C.M)
    (a b : Fin k) : (scalarMatrixUnits C k μ * g) a b = C.scalar μ * g a b := by
  change ((scalarMatrixUnits C k μ).val * g.val) a b = _
  rw [Matrix.mul_apply, Fintype.sum_eq_single a, scalarMatrixUnits_entry, ite_eq_left rfl]
  intro j hj
  rw [scalarMatrixUnits_entry, ite_eq_right (Ne.symm hj), zero_mul]

private theorem inverseAdjointMatrix_mem_upperUnipotent (g : GeneralLinear n C.M)
    (hg : g ∈ upperUnipotent n C.M) : inverseAdjointMatrix C g ∈ upperUnipotent n C.M := by
  have hg' := (upperUnipotent n C.M).inv_mem hg
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hzero : (g⁻¹) b.rev a.rev = (0 : C.M) :=
      hg'.1 (Fin.rev_lt_rev.mpr hab)
    rw [inverseAdjointMatrix_entry, hzero, map_zero]
  · intro a
    have hone : (g⁻¹) a.rev a.rev = (1 : C.M) := hg'.2 a.rev
    rw [inverseAdjointMatrix_entry, hone, map_one]

/-- Every upper unitriangular similitude in positive rank has multiplier one. -/
theorem multiplier_eq_one_of_mem_N_of_pos (hn : 0 < n) {g : C.G} (hg : g ∈ C.N) :
    C.multiplier g = 1 := by
  let a : Fin n := ⟨0, hn⟩
  have hU : C.linearMatrix g ∈ upperUnipotent n C.M := hg
  have hU' := C.inverseAdjointMatrix_mem_upperUnipotent (C.linearMatrix g) hU
  have h : C.linearMatrix g = scalarMatrixUnits C n (C.multiplier g) *
      inverseAdjointMatrix C (C.linearMatrix g) :=
    (mem_similitudes_iff_inverseAdjointMatrix C _ _).mp g.property
  have ha := congrArg (fun x : GeneralLinear n C.M => x a a) h
  change C.linearMatrix g a a =
    (scalarMatrixUnits C n (C.multiplier g) * inverseAdjointMatrix C (C.linearMatrix g)) a a at ha
  rw [hU.2, C.scalarMatrixUnits_mul_entry, hU'.2, mul_one] at ha
  exact Units.ext (C.scalar_closedEmbedding.injective (ha.symm.trans (map_one C.scalar).symm))

variable (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)

private theorem mem_T_iff_leviBlocks (x : C.standardLevi P) :
    x.val ∈ C.T ↔ ∀ i, (C.leviBlocks B P hP x i).val.IsDiag := by
  rw [C.mem_T_iff, ← C.leviEmbedding_leviBlocks B P hP x]
  constructor
  · intro h i a b hab
    rw [← B.leviEmbedding_apply_same]
    exact h ((B.index i).injective.ne hab)
  · intro h a b hab
    obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective a
    obtain ⟨⟨k, b⟩, rfl⟩ := B.indexEquiv.surjective b
    change (B.leviEmbedding C.M (C.leviBlocks B P hP x)) (B.index j a) (B.index k b) = 0
    by_cases hjk : j = k
    · subst k
      rw [B.leviEmbedding_apply_same]
      exact h j (fun he => hab (congrArg (B.index j) he))
    · exact B.leviEmbedding_apply_ne C.M _ _ _ hjk

private theorem mem_N_iff_leviBlocks (x : C.standardLevi P) :
    x.val ∈ C.N ↔ ∀ i, C.leviBlocks B P hP x i ∈ upperUnipotent (B.size i) C.M := by
  change C.linearMatrix x.val ∈ upperUnipotent n C.M ↔ _
  rw [← C.leviEmbedding_leviBlocks B P hP x]
  constructor
  · intro h i
    refine ⟨?_, ?_⟩
    · intro a b hab
      rw [← B.leviEmbedding_apply_same]
      exact h.1 (strictMono_index B i hab)
    · intro a
      rw [← B.leviEmbedding_apply_same]
      exact h.2 _
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective a
      obtain ⟨⟨k, b⟩, rfl⟩ := B.indexEquiv.surjective b
      change (B.leviEmbedding C.M (C.leviBlocks B P hP x)) (B.index j a) (B.index k b) = 0
      by_cases hjk : j = k
      · subst k
        rw [B.leviEmbedding_apply_same]
        exact (h j).1 ((strictMono_index B j).lt_iff_lt.mp hab)
      · exact B.leviEmbedding_apply_ne C.M _ _ _ hjk
    · intro a
      obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective a
      change (B.leviEmbedding C.M (C.leviBlocks B P hP x)) (B.index j a) (B.index j a) = 1
      rw [B.leviEmbedding_apply_same]
      exact (h j).2 a

private theorem leviBlocks_mem_of_retained (x : C.standardLevi P)
    {Q : (k : ℕ) → GeneralLinear k C.M → Prop}
    (hopp : ∀ i (g : GeneralLinear (B.size i.rev) C.M), Q _ g →
      Q _ (scalarMatrixUnits C (B.size i) (C.multiplier x.val) *
        C.inverseAdjointOppositeBlock B hB i g))
    (hL : ∀ i : LeadingBlock B, Q _ (C.leviBlocks B P hP x i.val))
    (hM : ∀ i : MiddleBlock B, Q _ (C.leviBlocks B P hP x i.val)) :
    ∀ i, Q _ (C.leviBlocks B P hP x i) := by
  have hc := (C.mem_blockSimilitudes_iff B hB _).mp (C.leviBlockEquiv B P hP hB x).property
  intro i
  rcases lt_trichotomy i i.rev with hi | hi | hi
  · exact hL ⟨i, hi⟩
  · exact hM ⟨i, hi⟩
  · have hj : i.rev < i.rev.rev := by simpa only [Fin.rev_rev] using hi
    rw [show C.leviBlocks B P hP x i = _ from hc i]
    exact hopp i _ (hL ⟨i.rev, hj⟩)

include hB in
private theorem mem_T_of_retained (x : C.standardLevi P)
    (hL : ∀ i : LeadingBlock B, (C.leviBlocks B P hP x i.val).val.IsDiag)
    (hM : ∀ i : MiddleBlock B, (C.leviBlocks B P hP x i.val).val.IsDiag) :
    x.val ∈ C.T := by
  apply (C.mem_T_iff_leviBlocks B P hP x).mpr
  refine C.leviBlocks_mem_of_retained B P hP hB x
    (Q := fun _ g => g.val.IsDiag) ?_ hL hM
  intro i g hg a b hab
  let D := C.antidiagonalRank (B.size i.rev)
  have hg' : g⁻¹.val.IsDiag :=
    (diag_mem_levi D _).mp (((BlockShape.singletons _).leviSubgroup _).inv_mem
      ((diag_mem_levi D _).mpr hg))
  have hrev : Fin.cast (size_rev_of_reverse_eq B hB i) b.rev ≠
      Fin.cast (size_rev_of_reverse_eq B hB i) a.rev := by
    intro he
    exact hab (Fin.rev_injective (Fin.cast_injective _ he.symm))
  rw [C.scalarMatrixUnits_mul_entry, inverseAdjointOppositeBlock_entry, hg' hrev,
    map_zero, mul_zero]

include hB in
private theorem mem_N_of_retained (x : C.standardLevi P) (hμ : C.multiplier x.val = 1)
    (hL : ∀ i : LeadingBlock B, C.leviBlocks B P hP x i.val ∈ upperUnipotent (B.size i.val) C.M)
    (hM : ∀ i : MiddleBlock B, C.leviBlocks B P hP x i.val ∈ upperUnipotent (B.size i.val) C.M) :
    x.val ∈ C.N := by
  apply (C.mem_N_iff_leviBlocks B P hP x).mpr
  refine C.leviBlocks_mem_of_retained B P hP hB x
    (Q := fun k g => g ∈ upperUnipotent k C.M) ?_ hL hM
  intro i g hg
  rw [hμ, map_one, one_mul]
  have hg' := (upperUnipotent (B.size i.rev) C.M).inv_mem hg
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hrev : Fin.cast (size_rev_of_reverse_eq B hB i) a.rev <
        Fin.cast (size_rev_of_reverse_eq B hB i) b.rev := Fin.rev_lt_rev.mpr hab
    have hzero : (g⁻¹) (Fin.cast (size_rev_of_reverse_eq B hB i) b.rev)
        (Fin.cast (size_rev_of_reverse_eq B hB i) a.rev) = (0 : C.M) := hg'.1 hrev
    rw [inverseAdjointOppositeBlock_entry, hzero, map_zero]
  · intro a
    rw [inverseAdjointOppositeBlock_entry, hg'.2, map_one]

/-- In the presence of a middle block, the Levi torus is the product of the
diagonal groups of the leading blocks and the smaller similitude torus. -/
theorem mem_T_iff_productMiddle (i : MiddleBlock B) (x : C.standardLevi P) :
    let p := C.leviProductEquivMiddle B P hP hB i x
    x.val ∈ C.T ↔ (∀ j : LeadingBlock B, (p.1 j).val.IsDiag) ∧
      p.2 ∈ (C.antidiagonalRank (B.size i.val)).T := by
  dsimp only
  rw [SimilitudeModel.mem_T_iff (C.antidiagonalRank (B.size i.val)),
    leviProductEquivMiddle_middle, linearMatrix_leviMiddleProjection]
  simp only [leviProductEquivMiddle_leading]
  constructor
  · intro h
    have hx := (C.mem_T_iff_leviBlocks B P hP x).mp h
    exact ⟨fun j => hx j.val, hx i.val⟩
  · intro h
    exact C.mem_T_of_retained B P hP hB x h.1
      (fun j => Subsingleton.elim i j ▸ h.2)

/-- With no middle block every multiplier is allowed in the Levi torus. -/
theorem mem_T_iff_productMultiplier (h : IsEmpty (MiddleBlock B)) (x : C.standardLevi P) :
    let p := C.leviProductEquivMultiplier B P hP hB h x
    x.val ∈ C.T ↔ ∀ j : LeadingBlock B, (p.1 j).val.IsDiag := by
  dsimp only
  simp only [leviProductEquivMultiplier_leading]
  exact ⟨fun hx j => (C.mem_T_iff_leviBlocks B P hP x).mp hx j.val,
    fun hx => C.mem_T_of_retained B P hP hB x hx (fun j => (h.false j).elim)⟩

/-- In the presence of a middle block the radical splits into upper
unitriangular general linear factors and the smaller similitude radical. -/
theorem mem_N_iff_productMiddle (i : MiddleBlock B) (x : C.standardLevi P) :
    let p := C.leviProductEquivMiddle B P hP hB i x
    x.val ∈ C.N ↔ (∀ j : LeadingBlock B, p.1 j ∈ upperUnipotent (B.size j.val) C.M) ∧
      p.2 ∈ (C.antidiagonalRank (B.size i.val)).N := by
  dsimp only
  let D := C.antidiagonalRank (B.size i.val)
  have hm (p : D.G) : p ∈ D.N ↔ D.linearMatrix p ∈ upperUnipotent (B.size i.val) C.M := Iff.rfl
  rw [leviProductEquivMiddle_middle, hm, linearMatrix_leviMiddleProjection]
  simp only [leviProductEquivMiddle_leading]
  constructor
  · intro h
    have hx := (C.mem_N_iff_leviBlocks B P hP x).mp h
    exact ⟨fun j => hx j.val, hx i.val⟩
  · intro h
    have hμ : C.multiplier x.val = 1 := by
      rw [← C.multiplier_leviMiddleProjection B P hP hB i x]
      refine D.multiplier_eq_one_of_mem_N_of_pos (B.positive i.val) ?_
      rw [hm, linearMatrix_leviMiddleProjection]
      exact h.2
    exact C.mem_N_of_retained B P hP hB x hμ h.1
      (fun j => Subsingleton.elim i j ▸ h.2)

/-- With no middle block the radical has just the leading unitriangular
factors, with multiplier equal to one. -/
theorem mem_N_iff_productMultiplier (hn : 0 < n) (h : IsEmpty (MiddleBlock B))
    (x : C.standardLevi P) :
    let p := C.leviProductEquivMultiplier B P hP hB h x
    x.val ∈ C.N ↔ (∀ j : LeadingBlock B, p.1 j ∈ upperUnipotent (B.size j.val) C.M) ∧
      p.2 = 1 := by
  dsimp only
  simp only [leviProductEquivMultiplier_leading, leviProductEquivMultiplier_multiplier]
  exact ⟨fun hx => ⟨fun j => (C.mem_N_iff_leviBlocks B P hP x).mp hx j.val,
    C.multiplier_eq_one_of_mem_N_of_pos hn hx⟩,
    fun hx => C.mem_N_of_retained B P hP hB x hx.2 hx.1 (fun j => (h.false j).elim)⟩

open Langlands.QuotientIntegration Langlands.HarishChandraSchwartz

/-- The diagonal subgroup of a general linear factor over the coefficient ring. -/
def diagonalBlock (k : ℕ) : Subgroup (GeneralLinear k C.M) :=
  (BlockShape.singletons k).leviSubgroup C.M

theorem mem_diagonalBlock_iff {k : ℕ} (g : GeneralLinear k C.M) :
    g ∈ C.diagonalBlock k ↔ g.val.IsDiag :=
  diag_mem_levi (C.antidiagonalRank k) g

private def leviSubgroupEquivProduct {J : Type*} [Group J] [TopologicalSpace J]
    (e : C.standardLevi P ≃ₜ* (∀ j : LeadingBlock B, GeneralLinear (B.size j.val) C.M) × J)
    {H : Subgroup C.G} (hH : H ≤ C.standardLevi P)
    (A : ∀ j : LeadingBlock B, Subgroup (GeneralLinear (B.size j.val) C.M))
    (K : Subgroup J) (he : ∀ x : C.standardLevi P, e x ∈ (Subgroup.pi Set.univ A).prod K ↔ x.val ∈ H) :
    H ≃ₜ* (∀ j : LeadingBlock B, A j) × K :=
  let restrict := subgroupContinuousMulEquiv e (H.subgroupOf (C.standardLevi P)) _ he
  let factors := prodSubgroupHomeomorph (Subgroup.pi Set.univ A) K
  let leading := piSubgroupContinuousMulEquiv A
  let splitLeading : (Subgroup.pi Set.univ A) × K ≃ₜ* (∀ j : LeadingBlock B, A j) × K :=
    { toMulEquiv := leading.toMulEquiv.prodCongr (MulEquiv.refl K)
      continuous_toFun := (leading.continuous.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := (leading.symm.continuous.comp continuous_fst).prodMk continuous_snd }
  (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hH).symm.trans
    (restrict.trans (factors.trans splitLeading))

/-- Torus coordinates with the torus of the smaller similitude group in the middle factor. -/
def leviTorusEquivMiddle (i : MiddleBlock B) :
    C.T ≃ₜ* (∀ j : LeadingBlock B, C.diagonalBlock (B.size j.val)) ×
      (C.antidiagonalRank (B.size i.val)).T :=
  C.leviSubgroupEquivProduct B P (C.leviProductEquivMiddle B P hP hB i)
    (C.torus_le_standardLevi P) (fun j => C.diagonalBlock (B.size j.val)) _ fun x => by
      have hm := C.mem_T_iff_productMiddle B P hP hB i x
      dsimp only at hm
      rw [Subgroup.mem_prod, Subgroup.mem_pi, hm]
      simp only [Set.mem_univ, true_implies, mem_diagonalBlock_iff]

/-- Torus coordinates with the full multiplier group when there is no middle block. -/
def leviTorusEquivMultiplier (h : IsEmpty (MiddleBlock B)) :
    C.T ≃ₜ* (∀ j : LeadingBlock B, C.diagonalBlock (B.size j.val)) × (⊤ : Subgroup Sˣ) :=
  C.leviSubgroupEquivProduct B P (C.leviProductEquivMultiplier B P hP hB h)
    (C.torus_le_standardLevi P) (fun j => C.diagonalBlock (B.size j.val)) _ fun x => by
      have hm := C.mem_T_iff_productMultiplier B P hP hB h x
      dsimp only at hm
      rw [Subgroup.mem_prod, Subgroup.mem_pi, hm]
      simp only [Set.mem_univ, true_implies, mem_diagonalBlock_iff,
        Subgroup.mem_top, and_true]

/-- Radical coordinates with the upper unitriangular radical of the smaller similitude group. -/
def leviRadicalEquivMiddle (i : MiddleBlock B) :
    C.leviBorelRadical P ≃ₜ* (∀ j : LeadingBlock B, upperUnipotent (B.size j.val) C.M) ×
      (C.antidiagonalRank (B.size i.val)).N :=
  C.leviSubgroupEquivProduct B P (C.leviProductEquivMiddle B P hP hB i)
    (H := C.leviBorelRadical P) inf_le_right
    (fun j => upperUnipotent (B.size j.val) C.M) _ fun x => by
      have hx : x.val ∈ C.leviBorelRadical P ↔ x.val ∈ C.N :=
        ⟨fun h => h.1, fun h => ⟨h, x.property⟩⟩
      have hm := C.mem_N_iff_productMiddle B P hP hB i x
      dsimp only at hm
      rw [hx, hm, Subgroup.mem_prod, Subgroup.mem_pi]
      simp only [Set.mem_univ, true_implies]

/-- Radical coordinates with the trivial multiplier subgroup when there is no middle block. -/
def leviRadicalEquivMultiplier (hn : 0 < n) (h : IsEmpty (MiddleBlock B)) :
    C.leviBorelRadical P ≃ₜ* (∀ j : LeadingBlock B, upperUnipotent (B.size j.val) C.M) ×
      (⊥ : Subgroup Sˣ) :=
  C.leviSubgroupEquivProduct B P (C.leviProductEquivMultiplier B P hP hB h)
    (H := C.leviBorelRadical P) inf_le_right
    (fun j => upperUnipotent (B.size j.val) C.M) _ fun x => by
      have hx : x.val ∈ C.leviBorelRadical P ↔ x.val ∈ C.N :=
        ⟨fun h => h.1, fun h => ⟨h, x.property⟩⟩
      have hm := C.mem_N_iff_productMultiplier B P hP hB hn h x
      dsimp only at hm
      rw [hx, hm, Subgroup.mem_prod, Subgroup.mem_pi]
      simp only [Set.mem_univ, true_implies, Subgroup.mem_bot]

end Langlands.BaseChange.Unitary.SimilitudeModel
