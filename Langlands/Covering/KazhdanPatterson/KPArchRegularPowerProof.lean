import Langlands.Covering.KazhdanPatterson.KPArchRegularPowerStatement
import Langlands.Covering.KazhdanPatterson.KPRegularPowerCompactness
import Langlands.Global.LocalModularCharacter.PlaceGlue

/-! # Compact sets of matrix roots at all infinite places -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL KPArchRadial JacquetLanglands Filter
open scoped _root_.Topology Manifold ContDiff
open private nilpotent_commuting_eq_zero from
  Langlands.Covering.KazhdanPatterson.KPRegularPowerCompactness

section Local

variable {F : Type} [NormedField F] {r n : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) F

private theorem normalize_arch_root (X : Mat) :
    ∃ t : F, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ (∀ i j, ‖(t • X) i j‖ ≤ 1) ∧
      (t = 1 ∨ ∃ i j, (t • X) i j = 1) := by
  by_cases h : ∀ i j, ‖X i j‖ ≤ 1
  · exact ⟨1, one_ne_zero, by simp, by simpa, Or.inl rfl⟩
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  have : Nonempty (Fin r) := ⟨i⟩
  obtain ⟨⟨k, l⟩, hkl⟩ := Finite.exists_max fun p : Fin r × Fin r => ‖X p.1 p.2‖
  have h1 : 1 < ‖X k l‖ := hij.trans_le (hkl (i,j))
  have hx : X k l ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h1)
  refine ⟨(X k l)⁻¹, inv_ne_zero hx, ?_, ?_, Or.inr ⟨k, l, ?_⟩⟩
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ h1.le
  · intro a b
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr hx), mul_one]
    exact hkl (a, b)
  · simp [hx]

private theorem embedding_matrix :
    _root_.Topology.IsEmbedding (Units.val : GeneralLinear r F → Mat) := by
  refine Units.isEmbedding_val_mk' (f := Inv.inv) ?_ ?_
  · intro A hA
    have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
    refine (continuousAt_matrix_inv A ?_).continuousWithinAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  · intro u
    exact (Matrix.coe_units_inv u).symm

/-- The normalization argument of `kpRegularPowerCompactness` with compact
closed norm balls. -/
theorem kpArchRegularPowerCompactness [ProperSpace F] (hn : n ≠ 0)
    (C : Set (GeneralLinear r F)) (hC : IsCompact C) (hreg : ∀ z ∈ C, IsRegularSemisimple z) :
    IsCompact {x : GeneralLinear r F | x ^ n ∈ C} := by
  let B : Set F := {t | ‖t‖ ≤ 1}
  have hB : IsCompact B := by
    simpa only [B, Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : F) 1
  let M := Matrix (Fin r) (Fin r) F
  let D : Set M := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => B
  have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hB
  let S : Set (F × M × GeneralLinear r F) := (B ×ˢ D ×ˢ C) ∩
    ({p | p.1 = 1} ∪ ⋃ i, ⋃ j, {p | p.2.1 i j = 1}) ∩
    {p | p.2.2.val * p.2.1 = p.2.1 * p.2.2.val} ∩ {p | p.2.1 ^ n = p.1 ^ n • p.2.2.val}
  have hS : IsCompact S := by
    have hz : Continuous (fun p : F × M × GeneralLinear r F => p.2.2.val) :=
      Units.continuous_val.comp continuous_snd.snd
    have hy : Continuous (fun p : F × M × GeneralLinear r F => p.2.1) := continuous_snd.fst
    refine (((hB.prod (hD.prod hC)).inter_right ?_).inter_right
      (isClosed_eq (hz.mul hy) (hy.mul hz))).inter_right
        (isClosed_eq (hy.pow n) ((continuous_fst.pow n).smul hz))
    refine (isClosed_eq continuous_fst continuous_const).union (isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun j => isClosed_eq ?_ continuous_const)
    exact (continuous_apply j).comp ((continuous_apply i).comp hy)
  have ht (p) (hp : p ∈ S) : p.1 ≠ 0 := by
    intro h0
    obtain ⟨⟨⟨⟨-, -, hc⟩, hu⟩, hcomm⟩, he⟩ := hp
    change p.2.1 ^ n = p.1 ^ n • p.2.2.val at he
    rw [h0, zero_pow hn, zero_smul] at he
    have hy : p.2.1 = 0 := nilpotent_commuting_eq_zero (hreg _ hc) hcomm ⟨n, he⟩
    rcases hu with hu | hu
    · exact zero_ne_one (h0.symm.trans hu)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
      change p.2.1 i j = 1 at hj
      rw [hy] at hj
      exact zero_ne_one (α := F) hj
  let f : F × M × GeneralLinear r F → M := fun p => p.1⁻¹ • p.2.1
  have hf : ContinuousOn f S := (continuous_fst.continuousOn.inv₀ ht).smul
    continuous_snd.fst.continuousOn
  rw [(@embedding_matrix F _ r).isCompact_iff]
  suffices Units.val '' {x : GeneralLinear r F | x ^ n ∈ C} = f '' S by
    rw [this]
    exact hS.image_of_continuousOn hf
  ext Y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht0, htB, hY, hu⟩ := normalize_arch_root x.val
    refine ⟨(t, t • x.val, x ^ n), ⟨⟨⟨⟨htB, ?_, hx⟩, ?_⟩, ?_⟩, ?_⟩, inv_smul_smul₀ ht0 _⟩
    · exact fun i _ j _ => hY i j
    · rcases hu with h | ⟨i, j, h⟩
      · exact Or.inl h
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, h⟩⟩)
    · change (x ^ n).val * (t • x.val) = (t • x.val) * (x ^ n).val
      rw [Units.val_pow_eq_pow_val, mul_smul_comm, smul_mul_assoc, (Commute.self_pow x.val n).eq]
    · change (t • x.val) ^ n = t ^ n • (x ^ n).val
      rw [_root_.smul_pow, Units.val_pow_eq_pow_val]
  · rintro ⟨p, hp, rfl⟩
    have he : (f p) ^ n = p.2.2.val := by
      change (p.1⁻¹ • p.2.1) ^ n = p.2.2.val
      rw [_root_.smul_pow, hp.2, inv_pow, inv_smul_smul₀ (pow_ne_zero n (ht _ hp))]
    have hu : IsUnit (f p) := (isUnit_pow_iff hn).mp (he.symm ▸ p.2.2.isUnit)
    refine ⟨hu.unit, ?_, hu.unit_spec⟩
    have he' : hu.unit ^ n = p.2.2 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, hu.unit_spec, he])
    change hu.unit ^ n ∈ C
    rw [he']
    exact hp.1.1.1.2.2

end Local

open scoped Classical Matrix.Norms.Operator

/-- A compact bound at each place suffices even if the original compact set
is not a product. Local smooth representatives on the resulting support
then define a smooth compactly supported kernel. -/
theorem kpArchRegularPower : KPArchRegularPowerStatement := by
  intro K _ _ r n hn C hC hreg
  let I := NumberField.InfinitePlace K
  let L := fun v : I => GeneralLinear r (KTheory.placeCompletion K (.inr v))
  let e := infiniteCoordinates K r
  let Cv := fun v : I => (fun x => e x v) '' C
  let D := fun v : I => {x : L v | x ^ n ∈ Cv v}
  have hD (v : I) : IsCompact (D v) := by
    obtain ⟨_, _⟩ := exists_normedSpace_real_infiniteCompletion v
    have : ProperSpace v.Completion := FiniteDimensional.proper_real _
    apply kpArchRegularPowerCompactness (F := v.Completion) hn (Cv v)
    · exact hC.image ((continuous_apply v).comp e.continuous)
    · rintro _ ⟨x, hx, rfl⟩
      exact hreg x hx v
  have hpi := isCompact_univ_pi hD
  have hroot : IsCompact {x : InfiniteAdelicGL K r | x ^ n ∈ C} := by
    refine (hpi.image e.symm.continuous).of_isClosed_subset (hC.isClosed.preimage
      (continuous_id.pow n)) ?_
    intro x hx
    refine ⟨e x, fun v _ => ?_, e.symm_apply_apply _⟩
    exact ⟨x ^ n, hx, congrFun (map_pow e x n) v⟩
  refine ⟨hroot, ?_⟩
  intro f hf hs
  have hu (x : InfiniteAdelicGL K r) : ∃ g : SmoothFunctions K r, f =ᶠ[𝓝 x] g.val := by
    by_cases hx : x ^ n ∈ C
    · exact hs x hx
    refine ⟨0, ?_⟩
    filter_upwards [hroot.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hf y hy
  have hsm : f ∈ smoothFunctions K r := by
    intro x
    let u := (archimedeanGLCoordinates K r).symm
    obtain ⟨g, hg⟩ := hu (u x)
    exact (g.property x).congr_of_eventuallyEq (hg.comp_tendsto (u.continuous.tendsto x))
  refine ⟨⟨⟨f, hsm⟩, ?_⟩, rfl⟩
  change IsCompact (closure (Function.support f))
  apply hroot.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun x hx => Classical.byContradiction fun h => hx (hf _ h)) hroot.isClosed

end Langlands.KazhdanPatterson
