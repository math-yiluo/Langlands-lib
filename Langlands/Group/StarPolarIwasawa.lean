import Langlands.Group.StarPolarCyclic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Sequences

/-! # Compact cyclic vectors for star-closed polar matrix groups -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix Filter Topology
open scoped ComplexOrder

namespace Langlands.Group.StarPolarCyclic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set `S` of complex matrices is a *star-closed polar group* if it is a group of invertible
matrices, stable under conjugate transpose, closed among invertible matrices, and every `g ∈ S`
has a unitary `k ∈ S` with `g * star k` positive definite. -/
structure IsStarPolar (S : Set (Matrix ι ι ℂ)) : Prop where
  one_mem : (1 : Matrix ι ι ℂ) ∈ S
  mul_mem {a b : Matrix ι ι ℂ} : a ∈ S → b ∈ S → a * b ∈ S
  isUnit {a : Matrix ι ι ℂ} : a ∈ S → IsUnit a
  inv_mem {a : Matrix ι ι ℂ} : a ∈ S → a⁻¹ ∈ S
  star_mem {a : Matrix ι ι ℂ} : a ∈ S → star a ∈ S
  closed {a : Matrix ι ι ℂ} : a ∈ closure S → IsUnit a → a ∈ S
  polar {g : Matrix ι ι ℂ} : g ∈ S → ∃ k ∈ S, k ∈ unitaryGroup ι ℂ ∧ (g * star k).PosDef

theorem isUnit_of_mem_unitaryGroup {k : Matrix ι ι ℂ} (hk : k ∈ unitaryGroup ι ℂ) : IsUnit k :=
  ⟨⟨k, star k, mem_unitaryGroup_iff.mp hk, mem_unitaryGroup_iff'.mp hk⟩, rfl⟩

theorem isCompact_unitaryGroup : IsCompact (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary
  intro U hU i j
  exact mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)

theorem commute_nonsing_inv_left {a b : Matrix ι ι ℂ} (ha : IsUnit a) (h : Commute a b) :
    Commute a⁻¹ b := by
  obtain ⟨u, rfl⟩ := ha
  rw [← coe_units_inv]
  exact h.units_inv_left

/-- A positive definite matrix commutes with every matrix commuting with its square. -/
theorem commute_of_posDef_of_commute_mul_self {p X : Matrix ι ι ℂ} (hp : p.PosDef)
    (h : Commute (p * p) X) : Commute p X := by
  have hsa : IsSelfAdjoint p := hp.isHermitian
  have hc : Commute (cfc Real.sqrt (p ^ 2)) X := by
    rw [sq]
    exact h.cfc_real _
  have hspec : ∀ x ∈ spectrum ℝ p, 0 < x := by
    intro x hx
    rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hp.eigenvalues_pos i
  have heq : cfc Real.sqrt (p ^ 2) = p := by
    rw [← cfc_comp_pow Real.sqrt 2 p]
    conv_rhs => rw [← cfc_id' ℝ p]
    exact cfc_congr fun x hx => Real.sqrt_sq (hspec x hx).le
  rwa [heq] at hc

namespace IsStarPolar

variable {S : Set (Matrix ι ι ℂ)}

theorem pow_mem (hS : IsStarPolar S) {a : Matrix ι ι ℂ} (ha : a ∈ S) (m : ℕ) : a ^ m ∈ S := by
  induction m with
  | zero => simpa using hS.one_mem
  | succ m ih =>
    rw [pow_succ]
    exact hS.mul_mem ih ha

/-- The unitary elements of a star-closed polar group form a compact set. -/
theorem isCompact_inter_unitary (hS : IsStarPolar S) :
    IsCompact (S ∩ (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) := by
  refine isCompact_unitaryGroup.of_isClosed_subset ?_ Set.inter_subset_right
  refine isClosed_of_closure_subset fun a ha => ?_
  have haU : a ∈ (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) :=
    isClosed_unitary.closure_subset (closure_mono Set.inter_subset_right ha)
  exact ⟨hS.closed (closure_mono Set.inter_subset_left ha) (isUnit_of_mem_unitaryGroup haU), haU⟩

/-- The elements of a star-closed polar group commuting with a fixed Hermitian matrix form a
star-closed polar group. -/
theorem inter_commute (hS : IsStarPolar S) {D : Matrix ι ι ℂ} (hD : D.IsHermitian) :
    IsStarPolar (S ∩ {x | Commute x D}) where
  one_mem := ⟨hS.one_mem, Commute.one_left D⟩
  mul_mem ha hb := ⟨hS.mul_mem ha.1 hb.1, ha.2.mul_left hb.2⟩
  isUnit ha := hS.isUnit ha.1
  inv_mem ha := ⟨hS.inv_mem ha.1, commute_nonsing_inv_left (hS.isUnit ha.1) ha.2⟩
  star_mem {a} ha := by
    refine ⟨hS.star_mem ha.1, ?_⟩
    have h := ha.2.star_star
    rwa [star_eq_conjTranspose D, hD.eq] at h
  closed {a} ha hu := by
    refine ⟨hS.closed (closure_mono Set.inter_subset_left ha) hu, ?_⟩
    have hcl : IsClosed {x : Matrix ι ι ℂ | x * D = D * x} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    exact hcl.closure_subset (closure_mono Set.inter_subset_right ha)
  polar {g} hg := by
    obtain ⟨k, hkS, hkU, hp⟩ := hS.polar hg.1
    have hkk : star k * k = 1 := (mem_unitaryGroup_iff'.mp hkU)
    have hgs : Commute (star g) D := by
      have h := hg.2.star_star
      rwa [star_eq_conjTranspose D, hD.eq] at h
    have hpp : (g * star k) * (g * star k) = g * star g := by
      have hH : star (g * star k) = g * star k := hp.isHermitian.eq
      calc (g * star k) * (g * star k) = (g * star k) * star (g * star k) := by rw [hH]
        _ = g * (star k * k) * star g := by
          rw [star_mul, star_star]
          noncomm_ring
        _ = g * star g := by rw [hkk, mul_one]
    have hc : Commute ((g * star k) * (g * star k)) D := by
      rw [hpp]
      exact hg.2.mul_left hgs
    have hpD := commute_of_posDef_of_commute_mul_self hp hc
    have hk : k = (g * star k)⁻¹ * g := by
      have hu := hp.isUnit
      calc k = (g * star k)⁻¹ * (g * star k) * k := by
            rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), one_mul]
        _ = (g * star k)⁻¹ * g := by
          rw [mul_assoc, mul_assoc, hkk, mul_one]
    refine ⟨k, ⟨hkS, ?_⟩, hkU, hp⟩
    rw [hk]
    exact (commute_nonsing_inv_left hp.isUnit hpD).mul_left hg.2

/-- The conjugate `star U * S * U` of a set of matrices, as the inverse image of `S` under
`x ↦ U * x * star U`. -/
def conjSet (U : Matrix ι ι ℂ) (S : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ) :=
  {x | U * x * star U ∈ S}

theorem conj_mul_conj {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (a b : Matrix ι ι ℂ) :
    U * (a * b) * star U = (U * a * star U) * (U * b * star U) := by
  have h : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  calc U * (a * b) * star U = U * a * (star U * U) * b * star U := by rw [h]; noncomm_ring
    _ = _ := by noncomm_ring

/-- Conjugation by a unitary matrix preserves star-closed polar groups. -/
theorem conj (hS : IsStarPolar S) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    IsStarPolar (conjSet U S) where
  one_mem := by
    change U * 1 * star U ∈ S
    rw [mul_one, mem_unitaryGroup_iff.mp hU]
    exact hS.one_mem
  mul_mem {a b} ha hb := by
    change U * (a * b) * star U ∈ S
    rw [conj_mul_conj hU]
    exact hS.mul_mem ha hb
  isUnit {a} ha := by
    have h : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
    have hU' : IsUnit U := isUnit_of_mem_unitaryGroup hU
    have hsU : IsUnit (star U) := isUnit_of_mem_unitaryGroup (Unitary.star_mem hU)
    have he : a = star U * (U * a * star U) * U := by
      calc a = (star U * U) * a * (star U * U) := by rw [h, one_mul, mul_one]
        _ = _ := by noncomm_ring
    rw [he]
    exact (hsU.mul (hS.isUnit ha)).mul hU'
  inv_mem {a} ha := by
    change U * a⁻¹ * star U ∈ S
    have h : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
    have hua : IsUnit a.det := (isUnit_iff_isUnit_det a).mp <| by
      have h' : star U * U = 1 := h
      have hU' : IsUnit U := isUnit_of_mem_unitaryGroup hU
      have hsU : IsUnit (star U) := isUnit_of_mem_unitaryGroup (Unitary.star_mem hU)
      have he : a = star U * (U * a * star U) * U := by
        calc a = (star U * U) * a * (star U * U) := by rw [h', one_mul, mul_one]
          _ = _ := by noncomm_ring
      rw [he]
      exact (hsU.mul (hS.isUnit ha)).mul hU'
    have hinv : (U * a * star U)⁻¹ = U * a⁻¹ * star U := by
      apply inv_eq_left_inv
      calc U * a⁻¹ * star U * (U * a * star U) = U * a⁻¹ * (star U * U) * a * star U := by
            noncomm_ring
        _ = U * (a⁻¹ * a) * star U := by rw [h]; noncomm_ring
        _ = 1 := by rw [nonsing_inv_mul _ hua, mul_one, mem_unitaryGroup_iff.mp hU]
    rw [← hinv]
    exact hS.inv_mem ha
  star_mem {a} ha := by
    change U * star a * star U ∈ S
    have h : star (U * a * star U) = U * star a * star U := by
      rw [star_mul, star_mul, star_star, mul_assoc]
    rw [← h]
    exact hS.star_mem ha
  closed {a} ha hu := by
    change U * a * star U ∈ S
    have hcont : Continuous fun x : Matrix ι ι ℂ => U * x * star U :=
      (continuous_const.mul continuous_id).mul continuous_const
    refine hS.closed ?_ ?_
    · exact map_mem_closure (f := fun x : Matrix ι ι ℂ => U * x * star U) hcont ha fun x hx => hx
    · exact ((isUnit_of_mem_unitaryGroup hU).mul hu).mul
        (isUnit_of_mem_unitaryGroup (Unitary.star_mem hU))
  polar {g} hg := by
    obtain ⟨k, hkS, hkU, hp⟩ := hS.polar hg
    have h : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
    have h' : U * star U = 1 := mem_unitaryGroup_iff.mp hU
    refine ⟨star U * k * U, ?_, ?_, ?_⟩
    · change U * (star U * k * U) * star U ∈ S
      have he : U * (star U * k * U) * star U = (U * star U) * k * (U * star U) := by noncomm_ring
      rw [he, h', one_mul, mul_one]
      exact hkS
    · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hU) hkU) hU
    · have he : g * star (star U * k * U) = Uᴴ * (U * g * star U * star k) * U := by
        rw [star_mul, star_mul, star_star, ← star_eq_conjTranspose]
        calc g * (star U * (star k * U)) = (star U * U) * g * (star U * star k * U) := by
              rw [h, one_mul]; noncomm_ring
          _ = _ := by noncomm_ring
      rw [he]
      refine hp.conjTranspose_mul_mul_same ?_
      intro x y hxy
      have := congrArg (fun z => star U *ᵥ z) hxy
      simpa only [mulVec_mulVec, h, one_mulVec] using this

end IsStarPolar

section Iwasawa

variable {S : Set (Matrix ι ι ℂ)} {w : ι → ℝ}

theorem star_diagonal_ofReal (w : ι → ℝ) :
    star (diagonal fun i => (w i : ℂ)) = diagonal fun i => (w i : ℂ) := by
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem diagonal_ofReal_pow (w : ι → ℝ) (m : ℕ) :
    (diagonal fun i => (w i : ℂ)) ^ m = diagonal fun i => (w i : ℂ) ^ m := by
  rw [diagonal_pow]
  rfl

/-- **Iwasawa-type factorization.** If a star-closed polar group contains a positive real diagonal
matrix `D = diag(w)`, every element is a unitary element times an element whose entries vanish
below the weight order: `b i j = 0` whenever `w i < w j`. -/
theorem exists_unitary_mul_upper (hS : IsStarPolar S) (hw : ∀ i, 0 < w i)
    (hD : (diagonal fun i => (w i : ℂ)) ∈ S) {g : Matrix ι ι ℂ} (hg : g ∈ S) :
    ∃ k ∈ S ∩ (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)), ∃ b ∈ S,
      (∀ i j, w i < w j → b i j = 0) ∧ g = k * b := by
  set D : Matrix ι ι ℂ := diagonal fun i => (w i : ℂ) with hDdef
  have hpol : ∀ m : ℕ, ∃ k ∈ S ∩ (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)),
      k * g * D ^ m = D ^ m * star (k * g) := by
    intro m
    obtain ⟨k, hkS, hkU, hp⟩ := hS.polar (hS.mul_mem (hS.pow_mem hD m) (hS.star_mem hg))
    refine ⟨k, ⟨hkS, hkU⟩, ?_⟩
    have hH : star (D ^ m * star g * star k) = D ^ m * star g * star k :=
      hp.isHermitian.eq
    have hDs : star (D ^ m) = D ^ m := by rw [star_pow, hDdef, star_diagonal_ofReal]
    rw [star_mul, star_mul, star_star, star_star, hDs] at hH
    rw [star_mul, ← mul_assoc, ← hH]
    noncomm_ring
  choose k hk hcomm using hpol
  have hFC : FirstCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℂ))
  obtain ⟨k₀, ⟨hk₀S, hk₀U⟩, φ, hφ, hlim⟩ := hS.isCompact_inter_unitary.tendsto_subseq hk
  refine ⟨star k₀, ⟨hS.star_mem hk₀S, Unitary.star_mem hk₀U⟩, k₀ * g, hS.mul_mem hk₀S hg, ?_, ?_⟩
  · intro i j hij
    have h1 : Tendsto (fun l => (k (φ l) * g) i j) atTop (𝓝 ((k₀ * g) i j)) :=
      (((continuous_id.mul continuous_const).matrix_elem i j).tendsto k₀).comp hlim
    let C : ℝ := ∑ c, ‖g c i‖
    have hbound : ∀ m, ‖(k m * g) i j‖ ≤ C * (w i / w j) ^ m := by
      intro m
      have he := congrFun (congrFun (hcomm m) i) j
      rw [hDdef, diagonal_ofReal_pow, mul_diagonal, diagonal_mul, star_apply] at he
      have hn := congrArg norm he
      rw [norm_mul, norm_mul, norm_star, norm_pow, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (hw i).le, Real.norm_of_nonneg (hw j).le] at hn
      have hji : ‖(k m * g) j i‖ ≤ C := by
        rw [mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary (hk m).2 j c)
      have hwj : 0 < w j ^ m := pow_pos (hw j) m
      rw [div_pow, mul_div_assoc', le_div_iff₀ hwj, hn, mul_comm C]
      exact mul_le_mul_of_nonneg_left hji (pow_nonneg (hw i).le m)
    have hr0 : Tendsto (fun m => C * (w i / w j) ^ m) atTop (𝓝 0) := by
      rw [← mul_zero C]
      refine tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (hw i).le (hw j).le) ((div_lt_one (hw j)).mpr hij))
    have h2 : Tendsto (fun l => (k (φ l) * g) i j) atTop (𝓝 0) :=
      squeeze_zero_norm (fun l => hbound (φ l)) (hr0.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  · rw [← mul_assoc, mem_unitaryGroup_iff'.mp hk₀U, one_mul]

/-- The weight-block-diagonal part of a matrix: the entries between indices of equal weight. -/
def leviPart (w : ι → ℝ) (b : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  of fun i j => if w i = w j then b i j else 0

theorem leviPart_commute (w : ι → ℝ) (b : Matrix ι ι ℂ) :
    Commute (leviPart w b) (diagonal fun i => (w i : ℂ)) := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [leviPart, of_apply]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

theorem diagonal_inv_mul_diagonal_ofReal (hw : ∀ i, 0 < w i) :
    (diagonal fun i => ((w i : ℂ))⁻¹) * (diagonal fun i => (w i : ℂ)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hw i).ne')

theorem diagonal_inv_ofReal (hw : ∀ i, 0 < w i) :
    (diagonal fun i => (w i : ℂ))⁻¹ = diagonal fun i => ((w i : ℂ))⁻¹ :=
  inv_eq_left_inv (diagonal_inv_mul_diagonal_ofReal hw)

/-- The weight-block-diagonal part of an element of a star-closed polar group whose entries vanish
below the weight order lies in the group: it is the limit of the conjugates `D⁻ᵐ b Dᵐ`. -/
theorem leviPart_mem (hS : IsStarPolar S) (hw : ∀ i, 0 < w i)
    (hD : (diagonal fun i => (w i : ℂ)) ∈ S) {b : Matrix ι ι ℂ} (hb : b ∈ S)
    (hup : ∀ i j, w i < w j → b i j = 0) : leviPart w b ∈ S := by
  set D : Matrix ι ι ℂ := diagonal fun i => (w i : ℂ) with hDdef
  set Dinv : Matrix ι ι ℂ := diagonal fun i => ((w i : ℂ))⁻¹ with hDinv
  have hDinvS : Dinv ∈ S := by
    rw [hDinv, ← diagonal_inv_ofReal hw]
    exact hS.inv_mem hD
  let c : ℕ → Matrix ι ι ℂ := fun m => Dinv ^ m * b * D ^ m
  have hc : ∀ m, c m ∈ S := fun m =>
    hS.mul_mem (hS.mul_mem (hS.pow_mem hDinvS m) hb) (hS.pow_mem hD m)
  have hentry : ∀ m i j, c m i j = b i j * ((w j / w i : ℝ) : ℂ) ^ m := by
    intro m i j
    simp only [c, hDdef, hDinv, diagonal_pow, mul_diagonal, diagonal_mul, Pi.pow_apply]
    have hi : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
    push_cast
    rw [div_pow, inv_pow]
    field_simp
  have hlim : Tendsto c atTop (𝓝 (leviPart w b)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [hentry, leviPart, of_apply]
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · rw [ite_eq_right h.ne, hup i j h]
      simp
    · rw [ite_eq_left h, h, div_self (hw j).ne']
      simp
    · rw [ite_eq_right h.ne']
      rw [← mul_zero (b i j)]
      refine tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hw j).le (hw i).le)]
      exact (div_lt_one (hw i)).mpr h
  have hcomm : Commute Dinv D := by
    change Dinv * D = D * Dinv
    rw [hDinv, hDdef, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hdet : ∀ m, (c m).det = b.det := by
    intro m
    have h1 : Dinv ^ m * D ^ m = 1 := by
      rw [← hcomm.mul_pow, hDinv, hDdef, diagonal_inv_mul_diagonal_ofReal hw, one_pow]
    have h2 := congrArg det h1
    rw [det_mul, det_one] at h2
    simp only [c, det_mul]
    calc (Dinv ^ m).det * b.det * (D ^ m).det = b.det * ((Dinv ^ m).det * (D ^ m).det) := by ring
      _ = b.det := by rw [h2, mul_one]
  have hdc : Continuous fun x : Matrix ι ι ℂ => x.det := continuous_id.matrix_det
  have hdetlim : (leviPart w b).det = b.det := by
    have hcd : (fun x : Matrix ι ι ℂ => x.det) ∘ c = fun _ => b.det := funext hdet
    have h1 := (hdc.tendsto (leviPart w b)).comp hlim
    rw [hcd] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hunit : IsUnit (leviPart w b) := by
    rw [isUnit_iff_isUnit_det, hdetlim, ← isUnit_iff_isUnit_det]
    exact hS.isUnit hb
  exact hS.closed (mem_closure_of_tendsto hlim (Eventually.of_forall hc)) hunit

/-- Dividing an element whose entries vanish below the weight order by its weight-block-diagonal
part leaves a weight-unitriangular matrix. -/
theorem isWeightUnitriangular_inv_leviPart_mul {b : Matrix ι ι ℂ} (hu : IsUnit (leviPart w b))
    (hup : ∀ i j, w i < w j → b i j = 0) :
    IsWeightUnitriangular w ((leviPart w b)⁻¹ * b) := by
  set L := leviPart w b with hL
  have hLinv : Commute L⁻¹ (diagonal fun i => (w i : ℂ)) :=
    commute_nonsing_inv_left hu (leviPart_commute w b)
  have hz : ∀ i c, w i ≠ w c → L⁻¹ i c = 0 := fun i c h =>
    apply_eq_zero_of_commute_diagonal (f := w) hLinv.eq h
  intro i j
  constructor
  · intro hij
    rw [mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hic : w i = w c
    · rw [hup c j (hic ▸ hij), mul_zero]
    · rw [hz i c hic, zero_mul]
  · intro hij
    have hLL : L⁻¹ * L = 1 := nonsing_inv_mul L ((isUnit_iff_isUnit_det L).mp hu)
    rw [← hLL, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hic : w i = w c
    · simp only [hL, leviPart, of_apply, ite_eq_left (hic.symm.trans hij)]
    · rw [hz i c hic, zero_mul, zero_mul]

end Iwasawa

end Langlands.Group.StarPolarCyclic
