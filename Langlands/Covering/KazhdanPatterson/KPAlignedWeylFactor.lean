import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
import Langlands.Covering.KazhdanPatterson.KPTorsionRootSeparation
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition
import Langlands.BaseChange.SemisimpleOrbitClosed

/-! # Weyl factors at tame powers with aligned torsion part -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson

open Filter BaseChange LocalField _root_.Algebra _root_.Polynomial
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open CharZeroLocalField (residueChar residueChar_prime valuation_natCast_eq_one)
open scoped _root_.Topology
open private norm_one_sub_pow_eq_of_tendsto residueNormalizedAbsoluteValue_eq_iff_norm_eq from
  Langlands.Covering.KazhdanPatterson.KPCoprimePowerDiscriminant
open private exists_diagonalUnits_of_regular_pow from
  Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

variable {r n m q : ℕ}

private theorem tame_ratio {E : Type*} [NormedField E] [IsUltrametricDist E]
    (hq : 0 < q) (hnq : n.Coprime q) (hn : ‖(n : E)‖ = 1)
    (hm : 0 < m) (hmE : ‖(m : E)‖ = 1) {a b x y : E}
    (hx : x ^ m = 1) (hy : y ^ m = 1) (hxy : x ^ n = y ^ n → x = y)
    (ha : Tendsto (fun j : ℕ => a ^ (q ^ j)) atTop (𝓝 x))
    (hb : Tendsto (fun j : ℕ => b ^ (q ^ j)) atTop (𝓝 y)) :
    ‖1 - a ^ n / b ^ n‖ = ‖1 - a / b‖ := by
  by_cases h : x = y
  · subst x
    have h0 : y ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hy; exact zero_ne_one hy
    rw [← div_pow]
    apply norm_one_sub_pow_eq_of_tendsto hq hnq hn
    have hr : Tendsto (fun j : ℕ => a ^ (q ^ j) / b ^ (q ^ j)) atTop (𝓝 (y / y)) := ha.div hb h0
    simpa only [div_pow, div_self h0] using hr
  · rw [kpTorsionRootSeparation (fun j => q ^ j) m a b x y (pow_pos hq) hm hmE hx hy h ha hb]
    apply kpTorsionRootSeparation (fun j => q ^ j) m _ _ (x ^ n) (y ^ n) (pow_pos hq) hm hmE
    · rw [pow_right_comm, hx, one_pow]
    · rw [pow_right_comm, hy, one_pow]
    · exact mt hxy h
    · simpa only [pow_right_comm a n] using ha.pow n
    · simpa only [pow_right_comm b n] using hb.pow n

section Algebra
variable {F E : Type} [Field F] [Field E] [Algebra F E]

private theorem recover_diagonal {s : GeneralLinear r F} (hs : s.val ∈ F[(s ^ n).val])
    (h : GeneralLinear r E) (t : Fin r → E)
    (ht : (h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) s * h).val = Matrix.diagonal t)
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
  rw [hp, Units.val_pow_eq_pow_val, ht, Matrix.diagonal_pow, WeylTorus.aeval_diagonal] at hw
  have hf (k : Fin r) : aeval (t k ^ n) P = t k := by
    simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply] using congrArg (fun A => A k k) hw
  exact (hf i).symm.trans ((congrArg (fun z => aeval z P) he).trans (hf j))

end Algebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The torsion part of a topological Jordan decomposition can be recovered
as a polynomial in its own power, over the ground field. -/
def HasAlignedTorsionPart (n : ℕ) (g : GeneralLinear r F) : Prop :=
  ∃ s u, IsTopologicalJordanDecomposition (residueChar F) g s u ∧ s.val ∈ F[(s ^ n).val]

local instance alignedNormedField : NontriviallyNormedField F := LocalGalois.localNormedField F

private theorem weyl_eq_of_split {g : GeneralLinear r F} (hg : HasAlignedTorsionPart n g)
    (hn : n.Coprime (residueChar F)) {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E]
    (h : GeneralLinear r E) (d : Fin r → Eˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) g * h = diagonalUnits d) :
    kpWeylDiscriminantFactor (g ^ n) = kpWeylDiscriminantFactor g := by
  classical
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.normedAlgebra F E
  let := LocalField.FiniteExtension.ultrametric F E
  obtain ⟨s, u, hj, hal⟩ := hg
  obtain ⟨m, hm, hpm, hs⟩ := hj.2.2.1
  let q := residueChar F ^ m.totient
  have hq := pow_pos (residueChar_prime F).pos m.totient
  have hlim : Tendsto (fun j : ℕ => g ^ (q ^ j)) atTop (𝓝 s) := by
    simpa only [q, pow_mul] using hj.tendsto_part (residueChar_prime F).pos hm hpm hs
  let φ := Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap F E)
  let T := fun z : GeneralLinear r F => h⁻¹ * φ z * h
  have hφ : Continuous φ := (continuous_algebraMap F E).generalLinearGroup_map
  have hT : Continuous T := (continuous_const.mul hφ).mul continuous_const
  have hpow (z : GeneralLinear r F) (k : ℕ) : T (z ^ k) = T z ^ k := by
    unfold T
    rw [map_pow]; simpa only [inv_inv] using (conj_pow (a := h⁻¹) (b := φ z) (i := k)).symm
  change T g = diagonalUnits d at hd
  have hd' (k : ℕ) : T (g ^ k) = diagonalUnits (d ^ k) := by rw [hpow, hd, map_pow]
  let t : Fin r → E := fun i => (T s).val i i
  have ht (i j : Fin r) := (((Units.continuous_val.matrix_elem i j).comp hT).tendsto s).comp hlim
  have hdiag : (T s).val = Matrix.diagonal t := by
    ext i j
    by_cases he : i = j
    · subst j; rw [Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ he]
    apply tendsto_nhds_unique (ht i j)
    simp only [Function.comp_def, hd', diagonalUnits_val, Matrix.diagonal_apply_ne _ he]
    exact tendsto_const_nhds
  have htm (i : Fin r) : t i ^ m = 1 := by
    have he : T s ^ m = 1 := by rw [← hpow, hs]; simp [T]
    have hmat := congrArg Units.val he
    rw [Units.val_pow_eq_pow_val, hdiag, Matrix.diagonal_pow, Units.val_one] at hmat
    simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.one_apply_eq] using
      congrArg (fun A => A i i) hmat
  have heval (i : Fin r) : Tendsto (fun j : ℕ => (d i : E) ^ (q ^ j)) atTop (𝓝 (t i)) := by
    simpa only [Function.comp_def, hd', diagonalUnits_val, Matrix.diagonal_apply_eq,
      Pi.pow_apply, Units.val_pow_eq_pow_val, t] using ht i i
  have hunit (k : ℕ) (hk : (residueChar F).Coprime k) : ‖(k : E)‖ = 1 := by
    have hval := valuation_natCast_eq_one F ((residueChar_prime F).coprime_iff_not_dvd.mp hk)
    rw [← map_natCast (algebraMap F E), norm_algebraMap', ← norm_one (α := F),
      le_antisymm_iff, LocalGalois.localNormedField_le, LocalGalois.localNormedField_le, hval, map_one]
    exact ⟨le_rfl, le_rfl⟩
  have hD : ‖algebraMap F E (weylDiscriminant (g ^ n))‖ =
      ‖algebraMap F E (weylDiscriminant g)‖ := by
    rw [map_weylDiscriminant_eq_prod_of_conj (algebraMap F E) _ h (d ^ n) (hd' n),
      map_weylDiscriminant_eq_prod_of_conj (algebraMap F E) _ h d hd, norm_prod, norm_prod]
    refine Finset.prod_congr rfl fun ij _ => ?_
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val]
    exact tame_ratio hq (hn.pow_right _) (hunit n hn.symm) hm (hunit m hpm)
      (htm _) (htm _) (recover_diagonal hal h t hdiag ij.1 ij.2) (heval _) (heval _)
  rw [norm_algebraMap', norm_algebraMap'] at hD
  unfold kpWeylDiscriminantFactor
  rw [(residueNormalizedAbsoluteValue_eq_iff_norm_eq _ _).mpr hD]

/-- Tame powering leaves the Weyl factor unchanged if the torsion part is
aligned and the power is regular semisimple. -/
theorem HasAlignedTorsionPart.weyl_eq {g : GeneralLinear r F} (hg : HasAlignedTorsionPart n g)
    (hn : n.Coprime (residueChar F)) (hr : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    kpWeylDiscriminantFactor (g ^ n) = kpWeylDiscriminantFactor g := by
  obtain ⟨h, d, hd⟩ := exists_diagonalUnits_of_regular_pow g hr
  exact weyl_eq_of_split hg hn h d hd

end Langlands.KazhdanPatterson
