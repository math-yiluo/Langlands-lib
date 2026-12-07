import Langlands.Group.GL.PositiveIntertwiningIntegral

/-! # Positive intertwining integrals of spherical functions: the Gindikin–Karpelevich form -/

noncomputable section

open MeasureTheory Matrix
open scoped NNReal ENNReal

namespace Langlands.GeneralLinear.PositiveSpherical

open Iwasawa

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

/-! ### Root values -/

section RootValues

variable (F) in
/-- The value `χ(e_i - e_j) q ^ (j - i)` of an exponent character at the root `(i, j)`. If `χ` is
the product of the half modulus `λ ↦ ∏_{a < b} q ^ ((λ b - λ a) / 2)` with a character `ν`, this
is `ν(e_i - e_j)`. -/
def rootValue (χ : ExponentCharacter m) (i j : Fin (m + 1)) : ℝ≥0ˣ :=
  χ (Multiplicative.ofAdd (Pi.single i 1 - Pi.single j 1)) *
    residueUnit F ^ ((j.val : ℤ) - (i.val : ℤ))

variable (F) in
/-- The convergence condition for `w`: every root `(i, j)` with `i < j` and `w j < w i` has root
value below one. -/
def RootCondition (w : Equiv.Perm (Fin (m + 1))) (χ : ExponentCharacter m) : Prop :=
  ∀ i j : Fin (m + 1), i < j → w j < w i → rootValue F χ i j < 1

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

include hk in
/-- The value of an adjacent transposition, as an integer. -/
theorem simpleReflection_val (t : Fin (m + 1)) :
    ((simpleReflection k k' t).val : ℤ) =
      (t.val : ℤ) + (if t = k then 1 else 0) - (if t = k' then 1 else 0) := by
  have hkk := ne_of_succ hk
  by_cases h1 : t = k
  · subst t
    rw [simpleReflection, Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_right hkk]
    omega
  · by_cases h2 : t = k'
    · subst t
      rw [simpleReflection, Equiv.swap_apply_right, ite_eq_right hkk.symm, ite_eq_left rfl]
      omega
    · rw [simpleReflection, Equiv.swap_apply_of_ne_of_ne h1 h2, ite_eq_right h1, ite_eq_right h2]
      ring

include hk in
/-- The simple reflection permutes the root values of the Weyl translate. -/
theorem rootValue_weylAction_simpleReflection (χ : ExponentCharacter m) (i j : Fin (m + 1)) :
    rootValue F (weylAction F (simpleReflection k k') χ) i j =
      rootValue F χ (simpleReflection k k' i) (simpleReflection k k' j) := by
  have hkk := ne_of_succ hk
  have hperm : permuteExponent (simpleReflection k k')
      (Multiplicative.ofAdd (Pi.single i 1 - Pi.single j 1 : Fin (m + 1) → ℤ)) =
      Multiplicative.ofAdd (Pi.single (simpleReflection k k' i) 1 -
        Pi.single (simpleReflection k k' j) 1 : Fin (m + 1) → ℤ) := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    funext t
    simp only [Pi.sub_apply, toAdd_ofAdd, Pi.single_apply]
    have e : ∀ a, (simpleReflection k k' t = a ↔ t = simpleReflection k k' a) := fun a => by
      rw [simpleReflection, Equiv.swap_apply_eq_iff]
    simp only [e]
  rw [rootValue, rootValue, weylAction_apply, hperm, inversionModulus_simpleReflection hk,
    mul_assoc, ← zpow_add]
  congr 2
  simp only [toAdd_ofAdd, Pi.sub_apply, Pi.single_apply]
  rw [simpleReflection_val hk, simpleReflection_val hk]
  split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> omega

end RootValues

/-! ### Matrix identities for a simple reflection -/

section Matrices

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

include hk in
/-- An adjacent transposition makes only the root `(k, k')` negative. -/
theorem lt_of_simpleReflection_lt {i j : Fin (m + 1)} (hij : i < j) (hne : ¬(i = k ∧ j = k')) :
    simpleReflection k k' i < simpleReflection k k' j := by
  rcases lt_trichotomy (simpleReflection k k' i) (simpleReflection k k' j) with h | h | h
  · exact h
  · exact absurd ((simpleReflection k k').injective h) hij.ne
  · refine absurd ((isInversionRoot_simpleReflection_iff hk).mp ⟨hij, ?_⟩) hne
    change (Equiv.swap k k')⁻¹ j < (Equiv.swap k k')⁻¹ i
    rw [Equiv.swap_inv]
    exact h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- Conjugating an upper unipotent matrix whose `(k, k')` entry vanishes by the simple
reflection gives an upper unipotent matrix. -/
theorem permutation_inv_conj_mem_upperUnipotent_of_entry {N : GeneralLinear (m + 1) F}
    (hN : N ∈ upperUnipotent (m + 1) F) (h0 : N k k' = 0) :
    (permutation (m + 1) F (simpleReflection k k'))⁻¹ * N *
      permutation (m + 1) F (simpleReflection k k') ∈ upperUnipotent (m + 1) F := by
  refine permutation_inv_conj_mem_upperUnipotent hN fun i j hji => ?_
  rw [permutation_inv_conj_entry]
  by_cases hkj : j = k ∧ i = k'
  · obtain ⟨rfl, rfl⟩ := hkj
    rw [simpleReflection, Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact h0
  · exact hN.1 (lt_of_simpleReflection_lt hk hji hkj)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- Moving an upper unipotent matrix past the elementary matrix `1 + c E_{k k'}` shifts `c` by
the `(k, k')` entry. -/
theorem transvection_conj_entry {u : GeneralLinear (m + 1) F} (hu : u ∈ upperUnipotent (m + 1) F)
    (c : F) :
    (transvectionUnit k k' (ne_of_succ hk) c * u *
      (transvectionUnit k k' (ne_of_succ hk) (u k k' + c))⁻¹) k k' = 0 := by
  rw [transvectionUnit_inv]
  change (transvection k k' c * u.val * transvection k k' (-(u k k' + c))) k k' = 0
  rw [mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same]
  have h1 : u.val k k = 1 := hu.2 k
  have h2 : u.val k' k' = 1 := hu.2 k'
  have h3 : u.val k' k = 0 := hu.1 (lt_of_succ hk)
  rw [h1, h2, h3]
  change u k k' + c * 1 + -(u k k' + c) * (1 + c * 0) = 0
  ring

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem torus_inv_eq_torus_neg {π : Fˣ} (lam : Fin (m + 1) → ℤ) :
    (torus π lam)⁻¹ = torus π (-lam) :=
  (eq_inv_of_mul_eq_one_left (by rw [← torus_add, neg_add_cancel, torus_zero])).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- Conjugating `1 + c E_{k k'}` by a diagonal power of `π` rescales `c`. -/
theorem torus_conj_transvection {π : Fˣ} (lam : Fin (m + 1) → ℤ) (c : F) :
    (torus π lam)⁻¹ * transvectionUnit k k' (ne_of_succ hk) c * torus π lam =
      transvectionUnit k k' (ne_of_succ hk) (((π ^ (lam k' - lam k) : Fˣ) : F) * c) := by
  rw [torus_inv_eq_torus_neg]
  apply Units.ext
  ext i j
  change (diagonalUnits (fun i => π ^ (-lam) i) * transvectionUnit k k' (ne_of_succ hk) c *
    diagonalUnits (fun i => π ^ lam i)) i j = transvection k k' _ i j
  rw [diagonalUnits_mul_mul_apply, transvectionUnit_val]
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs with h1 h2 h2
  · exact absurd (h2.1.trans (h1.trans h2.2.symm)) (ne_of_succ hk)
  · subst h1
    rw [add_zero, mul_one, ← Units.val_mul, ← zpow_add, Pi.neg_apply, neg_add_cancel,
      zpow_zero, Units.val_one]
  · obtain ⟨rfl, rfl⟩ := h2
    rw [zero_add, zero_add, mul_comm _ c, mul_assoc, ← Units.val_mul, ← zpow_add, Pi.neg_apply,
      neg_add_eq_sub, mul_comm]
  · rw [add_zero, mul_zero, zero_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating a diagonal power of `π` by a permutation permutes the exponents. -/
theorem permutation_inv_conj_torus {π : Fˣ} (w : Equiv.Perm (Fin (m + 1)))
    (lam : Fin (m + 1) → ℤ) :
    (permutation (m + 1) F w)⁻¹ * torus π lam * permutation (m + 1) F w =
      torus π (fun i => lam (w i)) := by
  apply Units.ext
  ext i j
  rw [permutation_inv_conj_entry]
  change diagonal (fun i => ((π ^ lam i : Fˣ) : F)) (w i) (w j) =
    diagonal (fun i => ((π ^ lam (w i) : Fˣ) : F)) i j
  simp only [diagonal_apply, w.injective.eq_iff]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- A rank-one matrix factorization of `s⁻¹ (1 + c E_{k k'})` for `c ≠ 0`. When `c⁻¹` is
integral, the last factor lies in `GL_{m+1}(𝒪_F)` and this is an Iwasawa decomposition. -/
theorem permutation_inv_mul_transvectionUnit {c : F} (hc : c ≠ 0) :
    (permutation (m + 1) F (simpleReflection k k'))⁻¹ * transvectionUnit k k' (ne_of_succ hk) c =
      transvectionUnit k k' (ne_of_succ hk) c⁻¹ *
        diagonalUnits (fun i => if i = k then -(Units.mk0 c hc)⁻¹
          else if i = k' then Units.mk0 c hc else 1) *
        transvectionUnit k' k (ne_of_succ hk).symm c⁻¹ := by
  have hkk := ne_of_succ hk
  apply Units.ext
  ext i j
  rw [permutation_inv, permutation_mul_entry, inv_inv, Units.val_mul, Units.val_mul,
    transvectionUnit_val, transvectionUnit_val, transvectionUnit_val, diagonalUnits_val]
  obtain hj | hj := eq_or_ne j k
  · subst j
    rw [mul_transvection_apply_same]
    obtain hi | hi := eq_or_ne i k
    · subst i
      rw [transvection_mul_apply_same, transvection_mul_apply_same]
      simp [simpleReflection, transvection, one_apply, hkk, hkk.symm, hc]
    · rw [transvection_mul_apply_of_ne (ha := hi), transvection_mul_apply_of_ne (ha := hi)]
      obtain hi' | hi' := eq_or_ne i k'
      · subst i
        simp [simpleReflection, transvection, one_apply, hkk.symm, hc]
      · simp [simpleReflection, Equiv.swap_apply_of_ne_of_ne hi hi', transvection, one_apply, hi,
          hi', Ne.symm hi]
  · rw [mul_transvection_apply_of_ne (hb := hj)]
    obtain hi | hi := eq_or_ne i k
    · subst i
      rw [transvection_mul_apply_same]
      by_cases hj' : j = k'
      · subst j
        simp [simpleReflection, transvection, one_apply, hkk, hkk.symm, hc]
      · simp [simpleReflection, transvection, one_apply, hkk, Ne.symm hj, Ne.symm hj']
    · rw [transvection_mul_apply_of_ne (ha := hi)]
      obtain hi' | hi' := eq_or_ne i k'
      · subst i
        simp [diagonal_apply, simpleReflection, transvection, one_apply, single_apply, hkk.symm,
          Ne.symm hj]
      · simp [diagonal_apply, simpleReflection, Equiv.swap_apply_of_ne_of_ne hi hi', transvection,
          one_apply, hi, hi', Ne.symm hi]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A diagonal matrix with unit entries lies in `GL_{m+1}(𝒪)`. -/
theorem diagonalUnits_mem_maximalCompact {d : Fin (m + 1) → Fˣ}
    (hd : ∀ i, ValuativeRel.valuation F (d i : F) = 1) : diagonalUnits d ∈ maximalCompact F m :=
  diagonalUnits_mem _ d hd

end Matrices

/-! ### The intertwining integral of a simple reflection -/

section SimpleIntegral

variable [MeasurableSpace F] [BorelSpace F] {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

omit [BorelSpace F] in
/-- The positive intertwining integral preserves right invariance under `GL_{m+1}(𝒪)`. -/
theorem intertwining_mul_integral (μF : Measure F) (w : Equiv.Perm (Fin (m + 1)))
    {Φ : GeneralLinear (m + 1) F → ℝ≥0∞} (hΦ : ∀ g, ∀ k ∈ maximalCompact F m, Φ (g * k) = Φ g)
    (y : GeneralLinear (m + 1) F) {k₀ : GeneralLinear (m + 1) F} (hk₀ : k₀ ∈ maximalCompact F m) :
    intertwining μF w Φ (y * k₀) = intertwining μF w Φ y := by
  unfold intertwining
  refine lintegral_congr fun X => ?_
  rw [← mul_assoc, hΦ _ _ hk₀]

include hk in
/-- The integral of a simple reflection is left invariant under the upper unipotent group. -/
theorem intertwining_simpleReflection_unipotent_mul (μF : Measure F) [μF.IsAddLeftInvariant]
    {Φ : GeneralLinear (m + 1) F → ℝ≥0∞}
    (hΦ : ∀ u ∈ upperUnipotent (m + 1) F, ∀ g, Φ (u * g) = Φ g)
    {u : GeneralLinear (m + 1) F} (hu : u ∈ upperUnipotent (m + 1) F)
    (y : GeneralLinear (m + 1) F) :
    intertwining μF (simpleReflection k k') Φ (u * y) =
      intertwining μF (simpleReflection k k') Φ y := by
  rw [intertwining_simpleReflection hk, intertwining_simpleReflection hk]
  have hpt : ∀ c, Φ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
      transvectionUnit k k' (ne_of_succ hk) c * (u * y)) =
      Φ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        transvectionUnit k k' (ne_of_succ hk) (u k k' + c) * y) := by
    intro c
    have hN : transvectionUnit k k' (ne_of_succ hk) c * u *
        (transvectionUnit k k' (ne_of_succ hk) (u k k' + c))⁻¹ ∈ upperUnipotent (m + 1) F :=
      mul_mem (mul_mem (transvectionUnit_mem_upperUnipotent (lt_of_succ hk) c) hu)
        (inv_mem (transvectionUnit_mem_upperUnipotent (lt_of_succ hk) _))
    have hv := permutation_inv_conj_mem_upperUnipotent_of_entry hk hN
      (transvection_conj_entry hk hu c)
    rw [← hΦ _ hv ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
      transvectionUnit k k' (ne_of_succ hk) (u k k' + c) * y)]
    congr 1
    group
  refine (lintegral_congr hpt).trans ?_
  exact lintegral_add_left_eq_self (fun c => Φ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
    transvectionUnit k k' (ne_of_succ hk) c * y)) (u k k' : F)

/-- Additive Haar measure scales by the inverse absolute value under multiplication. -/
theorem lintegral_mul_left_scaling (μF : Measure F) [μF.IsAddHaarMeasure] (f : F → ℝ≥0∞) {a : F}
    (ha : a ≠ 0) :
    ∫⁻ c, f (a * c) ∂μF =
      (((BaseChange.residueAbsoluteNNReal F a)⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ c, f c ∂μF := by
  rw [← smul_eq_mul, ← ENNReal.smul_def, ← lintegral_smul_measure,
    ← BaseChange.map_mul_residueAbsolute F μF a ha]
  exact (lintegral_map_equiv f (MeasurableEquiv.mulLeft₀ a ha)).symm

variable {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

omit [MeasurableSpace F] [BorelSpace F] in
include hπ in
theorem residueAbsoluteNNReal_uniformizer :
    BaseChange.residueAbsoluteNNReal F (π : F) = ((residueUnit F)⁻¹ : ℝ≥0ˣ) := by
  apply NNReal.eq
  change LocalField.residueNormalizedAbsoluteValue F π = _
  rw [LocalField.residueNormalizedAbsoluteValue_of_ord_one F hπ, Units.val_inv_eq_inv_val,
    residueUnit_val, NNReal.coe_inv, NNReal.coe_natCast]

omit [MeasurableSpace F] [BorelSpace F] in
include hπ in
theorem residueAbsoluteNNReal_zpow_inv (e : ℤ) :
    (BaseChange.residueAbsoluteNNReal F ((π ^ e : Fˣ) : F))⁻¹ = ((residueUnit F ^ e : ℝ≥0ˣ) : ℝ≥0) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, residueAbsoluteNNReal_uniformizer hπ,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, inv_zpow, inv_inv]

omit [MeasurableSpace F] [BorelSpace F] in
include hπ in
theorem residueAbsoluteNNReal_pow_inv (j : ℕ) :
    (BaseChange.residueAbsoluteNNReal F ((π : F) ^ j))⁻¹ = (residueUnit F : ℝ≥0) ^ j := by
  rw [map_pow, residueAbsoluteNNReal_uniformizer hπ, Units.val_inv_eq_inv_val, inv_pow, inv_inv]

include hk in
/-- Torus covariance of the integral of a simple reflection against a spherical function. -/
theorem intertwining_simpleReflection_torus_mul (μF : Measure F) [μF.IsAddHaarMeasure]
    (χ : ExponentCharacter m) (lam : Fin (m + 1) → ℤ) (y : GeneralLinear (m + 1) F) :
    intertwining μF (simpleReflection k k') (spherical hπ χ) (torus π lam * y) =
      ((weylAction F (simpleReflection k k') χ (Multiplicative.ofAdd lam) : ℝ≥0) : ℝ≥0∞) *
        intertwining μF (simpleReflection k k') (spherical hπ χ) y := by
  rw [intertwining_simpleReflection hk, intertwining_simpleReflection hk]
  have hpt : ∀ c, spherical hπ χ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
      transvectionUnit k k' (ne_of_succ hk) c * (torus π lam * y)) =
      ((χ (Multiplicative.ofAdd fun i => lam (simpleReflection k k' i)) : ℝ≥0) : ℝ≥0∞) *
        spherical hπ χ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
          transvectionUnit k k' (ne_of_succ hk) (((π ^ (lam k' - lam k) : Fˣ) : F) * c) * y) := by
    intro c
    rw [← spherical_torus_mul, ← torus_conj_transvection hk, ← permutation_inv_conj_torus]
    congr 1
    group
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_mul_left_scaling μF (fun c => spherical hπ χ
      ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        transvectionUnit k k' (ne_of_succ hk) c * y)) (Units.ne_zero _),
    residueAbsoluteNNReal_zpow_inv hπ, weylAction_apply, inversionModulus_simpleReflection hk,
    Units.val_mul, ENNReal.coe_mul, mul_assoc]
  rfl

include hk in
/-- The integral of a simple reflection against a spherical function is spherical. -/
theorem intertwining_simpleReflection_spherical (μF : Measure F) [μF.IsAddHaarMeasure]
    (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F) :
    intertwining μF (simpleReflection k k') (spherical hπ χ) g =
      intertwining μF (simpleReflection k k') (spherical hπ χ) 1 *
        spherical hπ (weylAction F (simpleReflection k k') χ) g :=
  eq_mul_spherical hπ
    (fun _ hu y => intertwining_simpleReflection_unipotent_mul hk μF
      (fun _ hv g => spherical_unipotent_mul hπ χ g hv) hu y)
    (fun y _ hk₀ => intertwining_mul_integral μF _
      (fun g _ hk => spherical_mul_integral hπ χ g hk) y hk₀)
    (fun lam y => intertwining_simpleReflection_torus_mul hk hπ μF χ lam y) g

omit [MeasurableSpace F] [BorelSpace F] in
include hk in
/-- The spherical function at `s⁻¹ (1 + c E_{k k'})`, where `j : ℕ` and `π ^ j c` is a unit. -/
theorem spherical_permutation_inv_mul_transvectionUnit (χ : ExponentCharacter m) {c : F}
    (hc : c ≠ 0) (j : ℕ) (hj : ValuativeRel.valuation F ((π : F) ^ j * c) = 1) :
    spherical hπ χ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
      transvectionUnit k k' (ne_of_succ hk) c) =
      ((χ (Multiplicative.ofAdd (Pi.single k 1 - Pi.single k' 1)) : ℝ≥0) : ℝ≥0∞) ^ j := by
  have hkk := ne_of_succ hk
  let v := ValuativeRel.valuation F
  have hπ1 : v (π : F) ≤ 1 := (isUniformizingElement_of_ord_eq_one hπ).1.le
  have hvc : v c⁻¹ = v (π : F) ^ j := by
    rw [map_inv₀]
    rw [map_mul, map_pow] at hj
    exact (eq_inv_of_mul_eq_one_left hj).symm
  have hcinv : c⁻¹ ∈ v.integer := by
    rw [Valuation.mem_integer_iff, hvc]
    exact pow_le_one' hπ1 j
  let cu := Units.mk0 c hc
  let un : Fˣ := π ^ (j : ℤ) * cu
  have hun : (un : F) = (π : F) ^ j * c := by
    simp only [un, cu, Units.val_mul, zpow_natCast, Units.val_mk0, Units.val_pow_eq_pow_val]
  let d : Fin (m + 1) → Fˣ := fun i => if i = k then -un⁻¹ else if i = k' then un else 1
  let lam : Fin (m + 1) → ℤ := j • (Pi.single k 1 - Pi.single k' 1)
  have hd : ∀ i, v (d i : F) = 1 := by
    intro i
    simp only [d]
    split_ifs
    · rw [Units.val_neg, Valuation.map_neg, Units.val_inv_eq_inv_val, map_inv₀, hun, hj, inv_one]
    · rw [hun, hj]
    · rw [Units.val_one, map_one]
  have hlamk : lam k = j := by simp [lam, hkk]
  have hlamk' : lam k' = -j := by simp [lam, hkk.symm]
  have hlam : ∀ i, i ≠ k → i ≠ k' → lam i = 0 := fun i h1 h2 => by simp [lam, h1, h2]
  have hD : diagonalUnits (fun i => if i = k then -(Units.mk0 c hc)⁻¹
      else if i = k' then Units.mk0 c hc else 1) = torus π lam * diagonalUnits d := by
    rw [torus, ← map_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply, d]
    by_cases h1 : i = k
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl, hlamk, zpow_natCast, mul_neg, mul_inv, ← mul_assoc,
        ← zpow_natCast, mul_inv_cancel, one_mul]
    · by_cases h2 : i = k'
      · subst i
        rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl, hlamk', ← mul_assoc,
          ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, hlam i h1 h2,
          zpow_zero, one_mul]
  rw [permutation_inv_mul_transvectionUnit hk hc,
    spherical_mul_integral hπ χ _ (transvectionUnit_mem_maximalCompact _ _ _ hcinv),
    spherical_unipotent_mul hπ χ _ (transvectionUnit_mem_upperUnipotent (lt_of_succ hk) _), hD,
    spherical_torus_mul, ← one_mul (diagonalUnits d),
    spherical_mul_integral hπ χ _ (diagonalUnits_mem_maximalCompact hd), spherical_one, mul_one,
    ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, ENNReal.coe_pow]

end SimpleIntegral

/-! ### Finiteness for a simple reflection -/

section SimpleFiniteness

variable [MeasurableSpace F] [BorelSpace F] {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
  {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

omit [MeasurableSpace F] [BorelSpace F] in
include hk in
/-- The spherical function at `s⁻¹ (1 + c E_{k k'})` is bounded by a geometric series of
indicators: on the set where `π ^ j c` is integral the `j`-th term is `χ(e_k - e_{k'}) ^ j`. -/
theorem spherical_permutation_inv_mul_transvectionUnit_le (χ : ExponentCharacter m) (c : F) :
    spherical hπ χ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
      transvectionUnit k k' (ne_of_succ hk) c * 1) ≤
      ∑' j : ℕ, ((fun c : F => (π : F) ^ j * c) ⁻¹' ((ValuativeRel.valuation F).integer : Set F)).indicator
        (fun _ => ((χ (Multiplicative.ofAdd (Pi.single k 1 - Pi.single k' 1)) : ℝ≥0) : ℝ≥0∞) ^ j) c := by
  let v := ValuativeRel.valuation F
  rw [mul_one]
  by_cases hc : c ∈ v.integer
  · have h1 : spherical hπ χ (permutation (m + 1) F (simpleReflection k k'))⁻¹ = 1 := by
      rw [← one_mul (permutation (m + 1) F (simpleReflection k k'))⁻¹,
        spherical_mul_integral hπ χ _ (inv_mem (permutation_mem_maximalCompact _)), spherical_one]
    rw [spherical_mul_integral hπ χ _ (transvectionUnit_mem_maximalCompact k k' _ hc), h1]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    rw [Set.indicator_of_mem (by simpa using hc), pow_zero]
  · have hc0 : c ≠ 0 := fun h => hc (h ▸ zero_mem _)
    have hπ1 : v (π : F) < 1 := (isUniformizingElement_of_ord_eq_one hπ).1
    have hπ0 : v (π : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr π.ne_zero
    obtain ⟨m₀, hm₀⟩ := (isUniformizingElement_of_ord_eq_one hπ).2 c hc0
    have hv1 : 1 < v c := not_le.mp fun h => hc ((Valuation.mem_integer_iff _ _).mpr h)
    have hneg : m₀ < 0 := by
      by_contra h
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
      rw [zpow_natCast] at hm₀
      exact absurd (hm₀ ▸ pow_le_one' hπ1.le n) (not_le.mpr hv1)
    set j := (-m₀).toNat with hjdef
    have hj : (j : ℤ) = -m₀ := Int.toNat_of_nonneg (by omega)
    have hvj : v ((π : F) ^ j * c) = 1 := by
      rw [map_mul, map_pow, hm₀, ← zpow_natCast, ← zpow_add₀ hπ0, hj, neg_add_cancel, zpow_zero]
    rw [spherical_permutation_inv_mul_transvectionUnit hk hπ χ hc0 j hvj]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum j)
    rw [Set.indicator_of_mem]
    change v ((π : F) ^ j * c) ≤ 1
    exact hvj.le

include hk in
/-- The integral of a simple reflection against a spherical function is finite when the root
value at `(k, k')` is below one. -/
theorem intertwining_simpleReflection_lt_top (μF : Measure F) [μF.IsAddHaarMeasure]
    {χ : ExponentCharacter m} (hχ : rootValue F χ k k' < 1) :
    intertwining μF (simpleReflection k k') (spherical hπ χ) 1 < ⊤ := by
  let v := ValuativeRel.valuation F
  let O : Set F := (v.integer : Set F)
  let x : ℝ≥0∞ := ((χ (Multiplicative.ofAdd (Pi.single k 1 - Pi.single k' 1)) : ℝ≥0) : ℝ≥0∞)
  let q : ℝ≥0∞ := ((residueUnit F : ℝ≥0) : ℝ≥0∞)
  have hO : MeasurableSet O := (Valuation.isOpen_integer (v := ValuativeRel.valuation F)).measurableSet
  have hOfin : μF O < ⊤ := (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_lt_top
  have hmeas : ∀ j : ℕ, Measurable fun c : F => (π : F) ^ j * c := fun j =>
    (continuous_const.mul continuous_id).measurable
  have hS : ∀ j : ℕ, MeasurableSet ((fun c : F => (π : F) ^ j * c) ⁻¹' O) := fun j =>
    hO.preimage (hmeas j)
  have hSj : ∀ j : ℕ, μF ((fun c : F => (π : F) ^ j * c) ⁻¹' O) = q ^ j * μF O := by
    intro j
    rw [← Measure.map_apply (hmeas j) hO,
      BaseChange.map_mul_residueAbsolute F μF _ (pow_ne_zero j π.ne_zero), Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul, residueAbsoluteNNReal_pow_inv hπ, ENNReal.coe_pow]
  have hxq : x * q < 1 := by
    have h := Units.val_lt_val.mpr hχ
    have he : (k'.val : ℤ) - (k.val : ℤ) = 1 := by omega
    rw [rootValue, he, zpow_one, Units.val_mul, Units.val_one] at h
    rw [← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact h
  rw [intertwining_simpleReflection hk]
  calc _ ≤ ∫⁻ c, ∑' j : ℕ, ((fun c : F => (π : F) ^ j * c) ⁻¹' O).indicator (fun _ => x ^ j) c ∂μF :=
        lintegral_mono fun c => spherical_permutation_inv_mul_transvectionUnit_le hk hπ χ c
    _ = ∑' j : ℕ, ∫⁻ c, ((fun c : F => (π : F) ^ j * c) ⁻¹' O).indicator (fun _ => x ^ j) c ∂μF :=
        lintegral_tsum fun j => (measurable_const.indicator (hS j)).aemeasurable
    _ = ∑' j : ℕ, (x * q) ^ j * μF O := by
        refine tsum_congr fun j => ?_
        rw [lintegral_indicator_const (hS j), hSj j, mul_pow, mul_assoc]
    _ = (1 - x * q)⁻¹ * μF O := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hxq)) hOfin

end SimpleFiniteness

/-! ### General Weyl elements -/

section General

variable [MeasurableSpace F] [BorelSpace F] {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

/-- A permutation other than the identity has a descent at some adjacent pair. -/
theorem exists_descent {w : Equiv.Perm (Fin (m + 1))} (hw : w ≠ 1) :
    ∃ k k' : Fin (m + 1), k.val + 1 = k'.val ∧ w k' < w k := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  apply hw
  have hmono : StrictMono w := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine lt_of_le_of_ne (h _ _ (by simp)) fun he => ?_
    exact absurd (w.injective he) (Fin.castSucc_lt_succ (i := i)).ne
  exact Equiv.ext fun i => congrFun hmono.eq_id i

theorem exists_adjacent_descent {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ≠ 1) :
    ∃ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 ∧ w j < w i := by
  cases n with
  | zero => exact (hw (Subsingleton.elim _ _)).elim
  | succ n =>
    obtain ⟨i, j, hij, h⟩ := exists_descent hw
    exact ⟨i, j, hij.symm, h⟩

theorem simpleReflection_mul_self (k k' : Fin (m + 1)) :
    simpleReflection k k' * simpleReflection k k' = 1 := by
  rw [simpleReflection, Equiv.swap_mul_self]

theorem permutationInversionCount_descent {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
    {w : Equiv.Perm (Fin (m + 1))} (hw : w k' < w k) :
    permutationInversionCount (m + 1) (w * simpleReflection k k' * simpleReflection k k') =
      permutationInversionCount (m + 1) (w * simpleReflection k k') +
        permutationInversionCount (m + 1) (simpleReflection k k') := by
  rw [mul_assoc, simpleReflection_mul_self, mul_one, permutationInversionCount_simpleReflection hk,
    permutationInversionCount_mul_simpleReflection hk hw]

include hπ in
/-- For a descent `w (k + 1) < w k`, the integral of `w` against a spherical function factors
through the simple reflection at `k`. -/
theorem intertwining_spherical_of_descent (μF : Measure F) [μF.IsAddHaarMeasure]
    {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val) {w : Equiv.Perm (Fin (m + 1))}
    (hw : w k' < w k) (χ : ExponentCharacter m) (y : GeneralLinear (m + 1) F) :
    intertwining μF w (spherical hπ χ) y =
      intertwining μF (simpleReflection k k') (spherical hπ χ) 1 *
        intertwining μF (w * simpleReflection k k')
          (spherical hπ (weylAction F (simpleReflection k k') χ)) y := by
  have hw' : w * simpleReflection k k' * simpleReflection k k' = w := by
    rw [mul_assoc, simpleReflection_mul_self, mul_one]
  have hs : intertwining μF (simpleReflection k k') (spherical hπ χ) =
      fun g => intertwining μF (simpleReflection k k') (spherical hπ χ) 1 *
        spherical hπ (weylAction F (simpleReflection k k') χ) g :=
    funext fun g => intertwining_simpleReflection_spherical hk hπ μF χ g
  conv_lhs => rw [← hw', intertwining_mul μF (permutationInversionCount_descent hk hw)
    (continuous_spherical hπ χ), hs]
  rw [intertwining_const_mul μF _ _ (continuous_spherical hπ _)]

include hπ in
/-- The integral of any `w` against the spherical function of `χ` is a multiple of the spherical
function of `w • χ`. -/
theorem intertwining_spherical (μF : Measure F) [μF.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin (m + 1))) (χ : ExponentCharacter m) (y : GeneralLinear (m + 1) F) :
    intertwining μF w (spherical hπ χ) y =
      intertwining μF w (spherical hπ χ) 1 * spherical hπ (weylAction F w χ) y := by
  suffices h : ∀ n, ∀ w : Equiv.Perm (Fin (m + 1)), permutationInversionCount (m + 1) w = n →
      ∀ χ y, intertwining μF w (spherical hπ χ) y =
        intertwining μF w (spherical hπ χ) 1 * spherical hπ (weylAction F w χ) y from
    h _ w rfl χ y
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn χ y
    by_cases hw : w = 1
    · subst hw
      rw [intertwining_one, intertwining_one, spherical_one, one_mul, weylAction_one]
    · obtain ⟨k, k', hk, hdesc⟩ := exists_descent hw
      have hlt : permutationInversionCount (m + 1) (w * simpleReflection k k') < n := by
        have := permutationInversionCount_mul_simpleReflection hk hdesc
        omega
      have hχ : weylAction F (w * simpleReflection k k') (weylAction F (simpleReflection k k') χ) =
          weylAction F w χ := by
        rw [← weylAction_mul (permutationInversionCount_descent hk hdesc), mul_assoc,
          simpleReflection_mul_self, mul_one]
      rw [intertwining_spherical_of_descent hπ μF hk hdesc χ y,
        intertwining_spherical_of_descent hπ μF hk hdesc χ 1, ih _ hlt _ rfl _ y, hχ, mul_assoc]

include hπ in
/-- The integral of `w` against the spherical function of `χ` is finite under the root
condition for `w`. -/
theorem intertwining_spherical_lt_top (μF : Measure F) [μF.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin (m + 1))) {χ : ExponentCharacter m} (hχ : RootCondition F w χ)
    (y : GeneralLinear (m + 1) F) : intertwining μF w (spherical hπ χ) y < ⊤ := by
  rw [intertwining_spherical hπ μF w χ y]
  refine ENNReal.mul_lt_top ?_ (spherical_ne_top hπ _ y).lt_top
  suffices h : ∀ n, ∀ w : Equiv.Perm (Fin (m + 1)), permutationInversionCount (m + 1) w = n →
      ∀ χ, RootCondition F w χ → intertwining μF w (spherical hπ χ) 1 < ⊤ from h _ w rfl χ hχ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn χ hχ
    by_cases hw : w = 1
    · subst hw
      rw [intertwining_one, spherical_one]
      exact ENNReal.one_lt_top
    · obtain ⟨k, k', hk, hdesc⟩ := exists_descent hw
      have hlt : permutationInversionCount (m + 1) (w * simpleReflection k k') < n := by
        have := permutationInversionCount_mul_simpleReflection hk hdesc
        omega
      rw [intertwining_spherical_of_descent hπ μF hk hdesc χ 1]
      refine ENNReal.mul_lt_top
        (intertwining_simpleReflection_lt_top hk hπ μF (hχ k k' (lt_of_succ hk) hdesc))
        (ih _ hlt _ rfl _ fun i j hij hwij => ?_)
      rw [rootValue_weylAction_simpleReflection hk]
      have hne : ¬(i = k ∧ j = k') := by
        rintro ⟨rfl, rfl⟩
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, simpleReflection, Equiv.swap_apply_right,
          Equiv.swap_apply_left] at hwij
        exact lt_asymm hdesc hwij
      exact hχ _ _ (lt_of_simpleReflection_lt hk hij hne) hwij

end General

end Langlands.GeneralLinear.PositiveSpherical
