import Langlands.Representation.Exponents.NormalizedIwahoriEigenCoefficient
import Langlands.Representation.Jacquet.IwahoriSquareIntegrableBound
import Langlands.Representation.Jacquet.IwahoriModulusIndex
import Langlands.Representation.Classification.ProductLeviTemperedExponentNecessityProof

/-! # Tempered matrix coefficients on weakly contracting rays -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Langlands.Jacquet

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
  (haar : Measure (G ⧸ Subgroup.center G)) [haar.IsHaarMeasure]

/-- Temperedness controls a geometric progression of coefficients on cells of
geometric volume, even if the cells overlap. -/
theorem weight_mul_norm_sq_le_one_of_tempered_cells
    (ρ : Representation ℂ G V) (c : UnitaryCentralCharacter ρ)
    (K : OpenSubgroup G) (a : G) (weight : ℕ) (hK : IsCompact (K : Set G))
    (hvol : ∀ n : ℕ, haar (centralCell K (a ^ n)) =
      (weight : ℝ≥0∞) ^ n * haar (QuotientGroup.mk '' (K : Set G)))
    (x : fixedVectors ρ K.toSubgroup) (ℓ : Module.Dual ℂ V)
    (hℓK : ∀ k ∈ K, ∀ y, ℓ (ρ k y) = ℓ y)
    (μ : ℂ) (hℓ : ℓ x ≠ 0) (hcoef : ∀ n : ℕ, ℓ (ρ (a ^ n) x) = μ ^ n * ℓ x)
    (hLp : ∀ ε : ℝ, 0 < ε → MemLp (c.coefficientNorm ℓ x) (ENNReal.ofReal (2 + ε)) haar) :
    (weight : ℝ) * ‖μ‖ ^ 2 ≤ 1 := by
  by_cases hμ : μ = 0
  · simp [hμ]
  let s := haar (QuotientGroup.mk '' (K : Set G))
  have hs : 0 < s.toReal := ENNReal.toReal_pos
    ((QuotientGroup.isOpenMap_coe _ K.isOpen).measure_pos haar
      ⟨_, Set.mem_image_of_mem _ K.one_mem⟩).ne'
    (hK.image continuous_quotient_mk').measure_lt_top.ne
  have hcell (n : ℕ) (y : G) (hy : y ∈ DoubleCoset.doubleCoset (a ^ n) K K) :
      matrixCoefficient ρ ℓ x y = μ ^ n * ℓ x := by
    obtain ⟨u, hu, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    have hxk : ρ k (x : V) = x := x.property ⟨k, hk⟩
    change ℓ (ρ (u * a ^ n * k) x) = _
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hxk, hℓK u hu, hcoef]
  have key (ε : ℝ) (hε : 0 < ε) : (weight : ℝ) * ‖μ‖ ^ (2 + ε) ≤ 1 := by
    have hr : 0 < 2 + ε := by positivity
    let f : G ⧸ Subgroup.center G → ℝ≥0∞ := fun z => ‖c.coefficientNorm ℓ x z‖ₑ ^ (2 + ε)
    have hI : ∫⁻ z, f z ∂haar < ⊤ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by simpa using hr) ENNReal.ofReal_ne_top (hLp ε hε).eLpNorm_lt_top
      rwa [ENNReal.toReal_ofReal hr.le] at h
    refine ProductLeviNecessity.le_one_of_forall_pow_mul_le
      (C0 := ‖ℓ x‖ ^ (2 + ε) * s.toReal) (I := (∫⁻ z, f z ∂haar).toReal)
      (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hℓ) _) hs) fun n => ?_
    have h : ‖μ ^ n * ℓ x‖ₑ ^ (2 + ε) * ((weight : ℝ≥0∞) ^ n * s) ≤ ∫⁻ z, f z ∂haar := by
      rw [show (weight : ℝ≥0∞) ^ n * s = _ from (hvol n).symm, ← setLIntegral_const]
      refine le_trans (setLIntegral_mono' (isOpen_centralCell K _).measurableSet ?_)
        (setLIntegral_le_lintegral _ _)
      rintro _ ⟨y, hy, rfl⟩
      dsimp only [f]
      rw [UnitaryCentralCharacter.coefficientNorm_mk, hcell n y hy, enorm_norm]
    have h' := ENNReal.toReal_mono hI.ne h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, norm_mul, norm_pow,
      Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_pow_comm (norm_nonneg _)] at h'
    rw [mul_pow]
    convert h' using 1
    ring
  have hcont : Continuous (fun ε : ℝ => (weight : ℝ) * ‖μ‖ ^ (2 + ε)) := by
    fun_prop (disch := positivity)
  have hlim := le_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)
  simpa using hlim

variable [LocallyCompactSpace G]

/-- A weakly contracting central point acts on normalized coinvariants of a
 tempered representation with eigenvalues in the closed unit disk. -/
theorem norm_le_one_of_tempered_weakContraction
    (ρ : Representation ℂ G V) (ht : IsTemperedModCenter ρ haar)
    (N M O : Subgroup G) (hN : IsClosed (N : Set G))
    (hMN : M ≤ Subgroup.normalizer N) (hMO : M ≤ Subgroup.normalizer O)
    (hunique : ∀ l ∈ O, ∀ m ∈ M, ∀ u ∈ N, ∀ l' ∈ O, ∀ m' ∈ M, ∀ u' ∈ N,
      l * m * u = l' * m' * u' → l = l' ∧ m = m' ∧ u = u')
    (hZ : Subgroup.center G ≤ M) (z : Subgroup.center M)
    (hbasis : ∀ L : OpenSubgroup M, ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      K.toSubgroup.comap M.subtype ≤ L.toSubgroup ∧
      IsWeakIwahoriContraction K N M O z.val.val ∧
      ∃ b : Subgroup.center M, IsIwahoriContraction K N M O b.val.val)
    (μ : ℂ) (v : Coinvariants ρ N) (hv : v ≠ 0)
    (he : characterTwistedAction ρ N M hMN (HaarModulus.closedInverseHalfCharacter N hN M hMN)
      z.val v = μ • v) : ‖μ‖ ≤ 1 := by
  obtain ⟨hadm, c, hLp⟩ := ht
  let η := HaarModulus.closedInverseHalfCharacter N hN M hMN
  let A := action ρ N M hMN
  let α := (η z.val : ℂ)⁻¹ * μ
  have hev : A z.val v = α • v := by
    change (η z.val : ℂ) • A z.val v = μ • v at he
    unfold α
    rw [mul_smul, ← he, inv_smul_smul₀ (Units.ne_zero _)]
  obtain ⟨L, hvL⟩ := isSmooth_action ρ N M hMN hadm.1 v
  obtain ⟨K, hK, hKL, ha, b, hb⟩ := hbasis L
  let H := K.toSubgroup.comap M.subtype
  let W := fixedVectors A H ⊓ Module.End.eigenspace (A z.val) α
  have hvW : v ∈ W := ⟨fun m => hvL ⟨m.val, hKL m.property⟩,
    Module.End.mem_eigenspace_iff.mpr hev⟩
  have : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have : FiniteDimensional ℂ (fixedVectors A H) :=
    finiteDimensional_fixedVectors_action_of_iwahoriContraction ρ hadm.1 hK hb hMN (hadm.2 K)
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (show W ≤ fixedVectors A H from inf_le_left)
  have hcomm (m : M) : A m * A b.val = A b.val * A m := by
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp b.property m]
  have hstable : ∀ w ∈ W, A b.val w ∈ W := by
    rintro w ⟨hw, hew⟩
    constructor
    · intro m
      change A m.val (A b.val w) = _
      rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, show A m.val w = w from hw m]
    · apply Module.End.mem_eigenspace_iff.mpr
      rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply,
        Module.End.mem_eigenspace_iff.mp hew, map_smul]
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue ((A b.val).restrict hstable)
  obtain ⟨w, hw⟩ := hβ.exists_hasEigenvector
  have hzb : Commute z.val.val b.val.val := congrArg Subtype.val
    (Subgroup.mem_center_iff.mp b.property z.val)
  obtain ⟨x, ℓ, hℓx, hℓK, hcoef⟩ :=
    exists_joint_eigen_coefficient_of_jacquet_eigenvector ρ hadm.1 K hK N M O hMN
      b.val.val z.val.val hb ha hzb (hadm.2 K) β α w.val (fun h => hw.2 (Subtype.ext h))
      w.property.1 (congrArg Subtype.val hw.apply_eq_smul)
      (Module.End.mem_eigenspace_iff.mp w.property.2)
  have hvol (n : ℕ) : haar (centralCell K (z.val.val ^ n)) =
      (iwahoriIndex K N z.val.val : ℝ≥0∞) ^ n * haar (QuotientGroup.mk '' (K : Set G)) := by
    have hc (m : G) (hm : m ∈ M) : Commute m z.val.val :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨m, hm⟩)
    rw [measure_centralCell haar hb.factor hunique hZ hMN hMO
      (fun m hm => ((hc m hm).pow_right n).eq) hK hN (ha.pow n)]
    have heq : iwahoriIndex K N (z.val.val ^ n) = iwahoriIndex K N z.val.val ^ n := by
      have h := norm_closedInverseHalfCharacter_sq hK hN M hMN (z.val ^ n) (ha.pow n).upper
      rw [map_pow, Units.val_pow_eq_pow_val, norm_pow, pow_right_comm,
        norm_closedInverseHalfCharacter_sq hK hN M hMN z.val ha.upper] at h
      exact_mod_cast h.symm
    rw [heq, Nat.cast_pow]
  have h := weight_mul_norm_sq_le_one_of_tempered_cells haar ρ c K z.val.val _ hK hvol x ℓ.val
    hℓK α hℓx (fun n => by simpa using hcoef n 0) (hLp ℓ x)
  rw [← norm_closedInverseHalfCharacter_sq hK hN M hMN z.val ha.upper,
    ← mul_pow, ← norm_mul, show (η z.val : ℂ) * α = μ from mul_inv_cancel_left₀ (Units.ne_zero _) μ] at h
  nlinarith [norm_nonneg μ]

end Langlands.Jacquet
