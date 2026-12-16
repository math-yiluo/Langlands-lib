import Langlands.Covering.KazhdanPatterson.KPReducedWeylFactor
import Langlands.Covering.KazhdanPatterson.KPTameSeparatedUnit

/-! # The reduced factor at a tame power with aligned torsion part -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson

open Filter BaseChange LocalField _root_.Algebra _root_.Polynomial
open CharZeroLocalField (residueChar residueChar_prime valuation_natCast_eq_one)
open scoped Classical _root_.Topology
open private tame_ratio from Langlands.Covering.KazhdanPatterson.KPAlignedWeylFactor
open private residueNormalizedAbsoluteValue_eq_iff_norm_eq from
  Langlands.Covering.KazhdanPatterson.KPCoprimePowerDiscriminant
open private triangularDiagonalUnit from Langlands.BaseChange.WeylDiscriminantRegularity

variable {r n : ℕ} {F E : Type} [Field F] [Field E]

private theorem diag_pow {A : Matrix (Fin r) (Fin r) E} (hA : A.IsUpperTriangular)
    (k : ℕ) (i : Fin r) : (A ^ k) i i = A i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hj | hj
      · rw [hA.pow k hj, zero_mul]
      · rw [hA hj, mul_zero]
    · simp

private theorem diag_aeval [Algebra F E] {A : Matrix (Fin r) (Fin r) E}
    (hA : A.IsUpperTriangular) (P : F[X]) (i : Fin r) :
    (aeval A P) i i = aeval (A i i) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_apply, hp, hq]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C,
      map_pow, map_pow, aeval_X, aeval_X, ← Algebra.smul_def, Matrix.smul_apply, diag_pow hA]
    exact Algebra.smul_def _ _

private theorem recover_diag [Algebra F E] {s : GeneralLinear r F} (hs : s.val ∈ F[(s ^ n).val])
    (h : GeneralLinear r E) (t : Fin r → E)
    (ht : (h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) s * h).val.IsUpperTriangular)
    (hd : ∀ i, (h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) s * h).val i i = t i)
    (i j : Fin r) (he : t i ^ n = t j ^ n) : t i = t j := by
  rw [adjoin_singleton_eq_range_aeval] at hs
  obtain ⟨P, hP⟩ := hs
  let f : Matrix (Fin r) (Fin r) F →ₐ[F] Matrix (Fin r) (Fin r) E :=
    (Algebra.ofId F E).mapMatrix
  change aeval (s ^ n).val P = s.val at hP
  have hu : aeval (f (s ^ n).val) P = f s.val := by rw [aeval_algHom_apply, hP]
  have hw := aeval_unit_conj P (f (s ^ n).val) h
  rw [hu] at hw
  let φ := Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap F E)
  change aeval (h⁻¹ * φ (s ^ n) * h).val P = (h⁻¹ * φ s * h).val at hw
  have hp : h⁻¹ * φ (s ^ n) * h = (h⁻¹ * φ s * h) ^ n := by
    rw [map_pow]; simpa only [inv_inv] using (conj_pow (a := h⁻¹) (b := φ s) (i := n)).symm
  rw [hp, Units.val_pow_eq_pow_val] at hw
  have hf (k : Fin r) : aeval (t k ^ n) P = t k := by
    rw [← hd, ← diag_pow ht, ← diag_aeval (ht.pow n) P, hw]
  exact (hf i).symm.trans ((congrArg (fun z => aeval z P) he).trans (hf j))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local instance reducedBaseNormedField : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance reducedBaseComplete : CompleteSpace F := LocalGalois.localNormedField_complete F
local instance reducedBaseUltrametric : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpReducedDiscriminant_conj (h g : GeneralLinear r F) :
    kpReducedDiscriminant (h⁻¹ * g * h) = kpReducedDiscriminant g := by
  unfold kpReducedDiscriminant
  rw [← kpAdjointPolynomial_conj h⁻¹ g, inv_inv]

private theorem reduced_norm_eq {g : GeneralLinear r F} (hg : HasAlignedTorsionPart n g)
    (hn : n.Coprime (residueChar F)) {L : Type} [NormedField L] [NormedAlgebra F L]
    [IsUltrametricDist L] (h : GeneralLinear r L)
    (hd : (h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) g * h).val.IsUpperTriangular) :
    ‖kpReducedDiscriminant (g ^ n)‖ = ‖kpReducedDiscriminant g‖ := by
  obtain ⟨s, u, hj, hal⟩ := hg
  obtain ⟨m, hm, hpm, hs⟩ := hj.2.2.1
  let q := residueChar F ^ m.totient
  have hq := pow_pos (residueChar_prime F).pos m.totient
  have hlim : Tendsto (fun j : ℕ => g ^ (q ^ j)) atTop (𝓝 s) := by
    simpa only [q, pow_mul] using hj.tendsto_part (residueChar_prime F).pos hm hpm hs
  let φ := Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap F L)
  let T := fun z : GeneralLinear r F => h⁻¹ * φ z * h
  have hφ : Continuous φ := (continuous_algebraMap F L).generalLinearGroup_map
  have hT : Continuous T := (continuous_const.mul hφ).mul continuous_const
  have hpow (z : GeneralLinear r F) (k : ℕ) : T (z ^ k) = T z ^ k := by
    unfold T
    rw [map_pow]; simpa only [inv_inv] using (conj_pow (a := h⁻¹) (b := φ z) (i := k)).symm
  change (T g).val.IsUpperTriangular at hd
  let d := fun i => (T g).val i i
  let t := fun i => (T s).val i i
  have ht (i j : Fin r) := (((Units.continuous_val.matrix_elem i j).comp hT).tendsto s).comp hlim
  have hu : (T s).val.IsUpperTriangular := by
    intro i j hij
    apply tendsto_nhds_unique (ht i j)
    simp only [Function.comp_def, hpow, Units.val_pow_eq_pow_val,
      show ∀ k : ℕ, ((T g).val ^ k) i j = 0 from fun k => hd.pow k hij]
    exact tendsto_const_nhds
  have htm (i : Fin r) : t i ^ m = 1 := by
    have he : T s ^ m = 1 := by rw [← hpow, hs]; simp [T]
    unfold t
    rw [← diag_pow hu, ← Units.val_pow_eq_pow_val, he, Units.val_one, Matrix.one_apply_eq]
  have heval (i : Fin r) : Tendsto (fun j : ℕ => d i ^ (q ^ j)) atTop (𝓝 (t i)) := by
    simpa only [Function.comp_def, hpow, Units.val_pow_eq_pow_val, diag_pow hd, d, t] using ht i i
  have hunit (k : ℕ) (hk : (residueChar F).Coprime k) : ‖(k : L)‖ = 1 := by
    have hval := valuation_natCast_eq_one F ((residueChar_prime F).coprime_iff_not_dvd.mp hk)
    rw [← map_natCast (algebraMap F L), norm_algebraMap', ← norm_one (α := F),
      le_antisymm_iff, LocalGalois.localNormedField_le, LocalGalois.localNormedField_le, hval, map_one]
    exact ⟨le_rfl, le_rfl⟩
  have hD : ‖kpReducedDiscriminant (T (g ^ n))‖ = ‖kpReducedDiscriminant (T g)‖ := by
    have hdn : (T g ^ n).val.IsUpperTriangular := by
      rw [Units.val_pow_eq_pow_val]; exact hd.pow n
    rw [hpow, kpReducedDiscriminant_triangular _ hdn, kpReducedDiscriminant_triangular _ hd,
      norm_prod, norm_prod]
    refine Finset.prod_congr rfl fun ij _ => ?_
    simp only [Units.val_pow_eq_pow_val, diag_pow hd]
    have he := tame_ratio hq (hn.pow_right _) (hunit n hn.symm) hm (hunit m hpm)
      (htm _) (htm _) (recover_diag hal h t hu (fun _ => rfl) ij.1 ij.2) (heval _) (heval _)
    have hiff : d ij.1 ^ n = d ij.2 ^ n ↔ d ij.1 = d ij.2 := by
      have hz : d ij.2 ≠ 0 := (triangularDiagonalUnit _ hd ij.2).ne_zero
      simpa only [norm_eq_zero, sub_eq_zero, eq_comm (a := (1 : L)),
        div_eq_one_iff_eq (pow_ne_zero n hz), div_eq_one_iff_eq hz] using
        congrArg (fun z : ℝ => z = 0) he |>.to_iff
    dsimp only [d] at hiff
    rw [hiff]
    split
    · rfl
    · exact he
  unfold T φ at hD
  rw [kpReducedDiscriminant_conj, kpReducedDiscriminant_conj,
    ← kpReducedDiscriminant_map, ← kpReducedDiscriminant_map, norm_algebraMap', norm_algebraMap'] at hD
  exact hD

/-- The reduced Weyl factor is unchanged under tame powering of an aligned
representative, without a regularity hypothesis. -/
theorem HasAlignedTorsionPart.reduced_eq {g : GeneralLinear r F} (hg : HasAlignedTorsionPart n g)
    (hn : n.Coprime (residueChar F)) : kpReducedWeylFactor (g ^ n) = kpReducedWeylFactor g := by
  let L := AlgebraicClosure F
  let : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField F L
  let : NormedAlgebra F L := spectralNorm.normedAlgebra F L
  let : IsUltrametricDist L := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    exact isNonarchimedean_spectralNorm
  obtain ⟨h, hd⟩ := exists_upper_conj (Matrix.GeneralLinearGroup.map (algebraMap F L) g)
  have he := reduced_norm_eq hg hn h hd
  unfold kpReducedWeylFactor
  rw [(residueNormalizedAbsoluteValue_eq_iff_norm_eq _ _).mpr he]

namespace KPLeviClass

def reducedNormalization (g : GeneralLinear (r+1) F) : ℂ := kpReducedWeylFactor g

theorem isTameNormalization_reduced (hn : n.Coprime (residueChar F)) :
    IsTameNormalization (r := r) (F := F) n reducedNormalization := by
  refine ⟨fun l g => ?_, fun g hg => ?_⟩
  · simp only [reducedNormalization, kpReducedWeylFactor, kpReducedDiscriminant_conj]
  · simp only [reducedNormalization, hg.reduced_eq hn]

end KPLeviClass
end Langlands.KazhdanPatterson
