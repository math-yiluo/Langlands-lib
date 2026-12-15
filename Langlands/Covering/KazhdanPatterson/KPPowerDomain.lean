import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.Algebra.Polynomial.Expand

/-! # Compact representatives for roots of conjugates of a compact set -/

noncomputable section
namespace Langlands.KazhdanPatterson

open Set Filter _root_.Topology HarmonicAnalysis UnitConjugation ConjugationDomain
open _root_.Polynomial Module
open BaseChange (unitConjugationAlgEquiv)

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

/-- An invariant clopen set of units containing all roots of the given set,
with a compact set of representatives inside it. -/
structure KPPowerDomain (n : ℕ) (ω : Set R) where
  domain : Set R
  clopen : IsClopen domain
  units : ∀ x ∈ domain, IsUnit x
  stable : ∀ (u : Rˣ) (x : R), x ∈ domain → conjugationHomeomorph u x ∈ domain
  contains : ∀ x : R, x ^ n ∈ ω → x ∈ domain
  reps : Set R
  compact : IsCompact reps
  subset : reps ⊆ domain
  covers : ∀ x ∈ domain, ∃ u : Rˣ, conjugationHomeomorph u x ∈ reps

private theorem integralRoots (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    [IsUltrametricDist F] [LocallyCompactSpace F] [Algebra F R] [FiniteDimensional F R]
    [ContinuousSMul F R] [IsSemisimpleRing R] {n : ℕ} (hn : 0 < n) (t : F) (ht0 : t ≠ 0) :
    ∃ K : Set R, IsCompact K ∧ ∀ x : R, (∀ i, ‖charpolyCoefficients F (t ^ n • x ^ n) i‖ ≤ 1) →
      ∃ u : Rˣ, conjugationHomeomorph u x ∈ K := by
  obtain ⟨K, hK, hconj⟩ := exists_isCompact_conj_of_integral F R
  refine ⟨(fun z => t⁻¹ • z) '' K, hK.image (continuous_const_smul _), fun x hx => ?_⟩
  let y := t ^ n • x ^ n
  let p := (_root_.Algebra.lmul F R y).charpoly
  have hpm : p.Monic := LinearMap.charpoly_monic _
  have hd : p.natDegree = finrank F R := LinearMap.charpoly_natDegree _
  have hc (i : ℕ) : ‖p.coeff i‖ ≤ 1 := by
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · exact hx ⟨i, hd ▸ hi⟩
    · rw [hi, hpm.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt hi, norm_zero]
      exact zero_le_one
  have hq (i : ℕ) : ‖(expand F n p).coeff i‖ ≤ 1 := by
    rw [coeff_expand hn]
    split
    · exact hc _
    · simp
  have he : aeval (t • x) (expand F n p) = 0 := by
    rw [expand_aeval, smul_pow]
    exact aeval_charpoly_lmul F y
  obtain ⟨u, hmem⟩ := hconj _ _ (hpm.expand hn) hq he
  refine ⟨u, _, hmem, ?_⟩
  change t⁻¹ • unitConjugationAlgEquiv (F := F) u (t • x) = _
  rw [map_smul, inv_smul_smul₀ ht0]
  rfl

set_option maxHeartbeats 500000 in
private theorem powerDomain_of_cutoff (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    [IsUltrametricDist F] [LocallyCompactSpace F] [Algebra F R] [FiniteDimensional F R]
    [IsModuleTopology F R] [IsSemisimpleRing R] {n : ℕ} (hn : 0 < n)
    (ω : Set R) (hω : IsCompact ω) (U : Set R) (hU : IsClopen U) (hωU : ω ⊆ U)
    (huU : ∀ x ∈ U, IsUnit x) (hstable : ∀ (u : Rˣ) (x : R), x ∈ U → conjugationHomeomorph u x ∈ U) :
    Nonempty (KPPowerDomain n ω) := by
  let B : Set R := {x | ∀ i, ‖charpolyCoefficients F x i‖ ≤ 1}
  have hB : IsClopen B := by
    have hb : B = ⋂ i, (fun x : R => charpolyCoefficients F x i) ⁻¹' Metric.closedBall 0 1 := by
      ext x
      simp [B]
    rw [hb]
    exact isClopen_iInter_of_finite fun i =>
      (IsUltrametricDist.isClopen_closedBall 0 one_ne_zero).preimage
        ((continuous_apply i).comp continuous_charpolyCoefficients)
  have h0 : (0 : R) ∈ B := by
    intro i
    simp [charpolyCoefficients, LinearMap.charpoly_zero, coeff_X_pow, i.isLt.ne]
  have hopen := hB.2.preimage (show Continuous (fun p : F × R => p.1 ^ n • p.2) from
    (continuous_fst.pow n).smul continuous_snd)
  obtain ⟨W, T, hW, -, hW0, hT, hWT⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : F))) hω hopen (by
      rintro ⟨a, k⟩ ⟨ha, _⟩
      simp only [mem_singleton_iff] at ha
      change a ^ n • k ∈ B
      simpa [ha, zero_pow hn.ne'] using h0)
  obtain ⟨t, ht, ht0⟩ := (show ∀ᶠ t : F in 𝓝[≠] 0, t ∈ W ∧ t ≠ 0 from
    (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (hW0 rfl))) self_mem_nhdsWithin)).exists
  let V := (fun x : R => x ^ n) ⁻¹' (U ∩ (fun x : R => t ^ n • x) ⁻¹' B)
  have hV : IsClopen V := (hU.inter (hB.preimage (continuous_const_smul _))).preimage
    (continuous_id.pow n)
  have hv (u : Rˣ) (x : R) (hx : x ∈ V) : conjugationHomeomorph u x ∈ V := by
    have he : (conjugationHomeomorph u x) ^ n = conjugationHomeomorph u (x ^ n) :=
      (map_pow (unitConjugationAlgEquiv (F := F) u) x n).symm
    change (conjugationHomeomorph u x) ^ n ∈ U ∩ (fun x : R => t ^ n • x) ⁻¹' B
    rw [he]
    refine ⟨hstable _ _ hx.1, fun i => ?_⟩
    have he' : t ^ n • conjugationHomeomorph u (x ^ n) = conjugationHomeomorph u (t ^ n • x ^ n) :=
      (map_smul (unitConjugationAlgEquiv (F := F) u) (t ^ n) (x ^ n)).symm
    change ‖charpolyCoefficients F (t ^ n • conjugationHomeomorph u (x ^ n)) i‖ ≤ 1
    rw [he', charpolyCoefficients_conjugation]
    exact hx.2 i
  obtain ⟨K, hK, hconj⟩ := integralRoots (R := R) F hn t ht0
  have huu (x : R) (hx : x ∈ V) : IsUnit x :=
    (isUnit_pow_iff hn.ne').mp (huU (x ^ n) hx.1)
  have hroot (x : R) (hx : x ^ n ∈ ω) : x ∈ V := by
    have hb : (t, x ^ n) ∈ (fun p : F × R => p.1 ^ n • p.2) ⁻¹' B :=
      hWT (a := (t, x ^ n)) ⟨ht, hT hx⟩
    exact ⟨hωU hx, hb⟩
  have hcover (x : R) (hx : x ∈ V) : ∃ u : Rˣ, conjugationHomeomorph u x ∈ K ∩ V := by
    obtain ⟨u, hmem⟩ := hconj x hx.2
    exact ⟨u, hmem, hv u x hx⟩
  exact ⟨⟨V, hV, huu, hv, hroot, K ∩ V, hK.inter_right hV.1, inter_subset_right, hcover⟩⟩

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra F R] [FiniteDimensional F R]
  [IsModuleTopology F R] [IsSemisimpleRing R]

omit [IsSemisimpleRing R] in
include F in
private theorem exists_unit_cutoff (ω : Set R) (hω : IsCompact ω) (hu : ∀ x ∈ ω, IsUnit x) :
    ∃ V : Set R, IsClopen V ∧ ω ⊆ V ∧ (∀ x ∈ V, IsUnit x) ∧
      ∀ (u : Rˣ) (x : R), x ∈ V → conjugationHomeomorph u x ∈ V := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  let b := Module.finBasis F R
  let ρ := _root_.Algebra.leftMulMatrix b
  let δ : R →* F := Matrix.detMonoidHom.comp ρ.toMonoidHom
  have hρ : Continuous ρ := IsModuleTopology.continuous_of_linearMap ρ.toLinearMap
  have hd : Continuous δ := hρ.matrix_det
  have he (x : R) : δ x ≠ 0 ↔ IsUnit x := by
    change (ρ x).det ≠ 0 ↔ _
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, _root_.Algebra.leftMulMatrix_apply,
      LinearMap.isUnit_toMatrix_iff, _root_.Algebra.lmul_isUnit_iff]
  obtain ⟨U, hU, hωU, hU0⟩ := SchwartzBruhat.exists_isClopen_between (hω.image hd)
    (isOpen_ne_fun continuous_id (continuous_const (y := (0 : F)))) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (he x).mpr (hu _ hx))
  refine ⟨δ ⁻¹' U, hU.preimage hd, fun x hx => hωU ⟨x, hx, rfl⟩,
    fun x hx => (he x).mp (hU0 hx), fun u x hx => ?_⟩
  change δ (u.val * x * (↑u⁻¹ : R)) ∈ U
  rw [map_mul, map_mul, mul_comm (δ u.val), mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  exact hx

set_option maxHeartbeats 500000 in
include F in
/-- Roots of conjugates of a compact set of units have compact representatives
in an invariant clopen set of units, for every positive exponent. -/
theorem kpPowerDomain_nonempty {n : ℕ} (hn : 0 < n) (ω : Set R) (hω : IsCompact ω)
    (hu : ∀ x ∈ ω, IsUnit x) : Nonempty (KPPowerDomain n ω) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  obtain ⟨U, hU, hωU, huU, hstable⟩ := exists_unit_cutoff F ω hω hu
  exact powerDomain_of_cutoff F hn ω hω U hU hωU huU hstable

end Langlands.KazhdanPatterson
