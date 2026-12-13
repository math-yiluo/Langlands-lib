import Langlands.BaseChange.RegularCentralizer
import Langlands.BaseChange.CyclicInductionRegularDensity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement

/-! # Compactness of matrix roots over the regular semisimple locus -/

namespace Langlands.KazhdanPatterson

open JacquetLanglands (IsRegularSemisimple)
open _root_.Polynomial

private theorem nilpotent_commuting_eq_zero_of_split {K : Type} [Field K] [IsAlgClosed K]
    {r : ℕ} {Z Y : Matrix (Fin r) (Fin r) K} (hZ : Z.charpoly.Separable)
    (hc : Commute Z Y) (hn : IsNilpotent Y) : Y = 0 := by
  let e : Matrix (Fin r) (Fin r) K ≃ₐ[K] Module.End K (Fin r → K) := Matrix.toLinAlgEquiv'
  let a := e Z
  let b := e Y
  have h : Commute a b := hc.map e
  have hb : IsNilpotent b := hn.map e
  have hsep : a.charpoly.Separable := by
    change Z.toLin'.charpoly.Separable
    rwa [Matrix.charpoly_toLin']
  have hs : a.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree a.aeval_self_charpoly
  apply e.injective
  rw [map_zero, ← LinearMap.eqLocus_eq_top, eq_top_iff, ← hs.iSup_eigenspace_eq_top]
  apply iSup_le
  intro ev
  have hdim : Module.finrank K (a.eigenspace ev) ≤ 1 :=
    (a.finrank_eigenspace_le ev).trans (rootMultiplicity_le_one_of_separable hsep ev)
  obtain ⟨v, hv⟩ := ((a.eigenspace ev).finrank_le_one_iff_isPrincipal.mp hdim).principal
  have hv' : v ∈ a.eigenspace ev := hv.symm ▸ Submodule.mem_span_singleton_self v
  have hvb : b v ∈ a.eigenspace ev := Module.End.mapsTo_genEigenspace_of_comm h ev 1 hv'
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hv ▸ hvb)
  rw [hv, Submodule.span_le]
  rintro w (rfl : w = v)
  change b w = 0
  by_cases hw : w = 0
  · rw [hw, map_zero]
  have hev : b.HasEigenvector t w := ⟨Module.End.mem_eigenspace_iff.mpr ht.symm, hw⟩
  have ht0 := isNilpotent_iff_eq_zero.mp
    ((Module.End.hasEigenvalue_of_hasEigenvector hev).isNilpotent_of_isNilpotent hb)
  rw [← ht, ht0, zero_smul]

private theorem nilpotent_commuting_eq_zero {F : Type} [Field F] {r : ℕ}
    {Z Y : Matrix (Fin r) (Fin r) F} (hZ : Z.charpoly.Separable)
    (hc : Commute Z Y) (hn : IsNilpotent Y) : Y = 0 := by
  let e := (algebraMap F (AlgebraicClosure F)).mapMatrix (m := Fin r)
  have hs : (e Z).charpoly.Separable := by
    change (Z.map (algebraMap F (AlgebraicClosure F))).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hZ.map
  have he : e Y = e 0 := (nilpotent_commuting_eq_zero_of_split hs (hc.map e)
    (hn.map e)).trans (map_zero e).symm
  ext i j
  apply (algebraMap F (AlgebraicClosure F)).injective
  exact congrArg (fun M : Matrix (Fin r) (Fin r) (AlgebraicClosure F) => M i j) he

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}

local notation "Mat" => Matrix (Fin r) (Fin r) F
local notation "abv" => LocalField.residueNormalizedAbsoluteValue F

private theorem normalize_root (X : Mat) :
    ∃ t : F, t ≠ 0 ∧ abv t ≤ 1 ∧ (∀ i j, abv ((t • X) i j) ≤ 1) ∧
      (t = 1 ∨ ∃ i j, (t • X) i j = 1) := by
  by_cases h : ∀ i j, abv (X i j) ≤ 1
  · exact ⟨1, one_ne_zero, by simp, by simpa, Or.inl rfl⟩
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  have : Nonempty (Fin r) := ⟨i⟩
  obtain ⟨⟨k, l⟩, hkl⟩ := Finite.exists_max fun p : Fin r × Fin r => abv (X p.1 p.2)
  have h1 : 1 < abv (X k l) := hij.trans_le (hkl (i, j))
  have hx : X k l ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact (not_lt_of_ge zero_le_one) h1
  refine ⟨(X k l)⁻¹, inv_ne_zero hx, ?_, ?_, Or.inr ⟨k, l, ?_⟩⟩
  · rw [map_inv₀]
    exact inv_le_one_of_one_le₀ h1.le
  · intro a b
    rw [Matrix.smul_apply, smul_eq_mul, AbsoluteValue.map_mul, map_inv₀,
      inv_mul_le_iff₀ (AbsoluteValue.pos _ hx), mul_one]
    exact hkl (a, b)
  · simp [hx]

/-- The inverse image of a compact set of regular semisimple elements under a
positive power map is compact. -/
def KPRegularPowerCompactnessStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ}, n ≠ 0 → ∀ C : Set (GeneralLinear r F), IsCompact C →
    (∀ z ∈ C, IsRegularSemisimple z) → IsCompact {x : GeneralLinear r F | x ^ n ∈ C}

theorem kpRegularPowerCompactness : KPRegularPowerCompactnessStatement := by
  intro F _ _ _ _ r n hn C hC hreg
  have := LocalFieldTopology.t2Space F
  let B : Set F := {t | LocalField.residueNormalizedAbsoluteValue F t ≤ 1}
  have hB : IsCompact B := LocalField.isCompact_residueNormalizedAbsoluteValue_le F 1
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
  rw [(BaseChange.isEmbedding_generalLinear_val r).isCompact_iff]
  suffices Units.val '' {x : GeneralLinear r F | x ^ n ∈ C} = f '' S by
    rw [this]
    exact hS.image_of_continuousOn hf
  ext Y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht0, htB, hY, hu⟩ := normalize_root x.val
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

end Langlands.KazhdanPatterson
