import Langlands.BaseChange.BlockDiagonalCosetConstantTerm
import Langlands.BaseChange.ParabolicRadicalLeftScaling
import Langlands.BaseChange.ParahoricOrderSlice

/-! # The un-averaged constant term of a parahoric order slice -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet GeneralLinear HarmonicAnalysis
  MeasureTheory ParabolicConstantTerm ParahoricCosetConstantTerm RotationCosetTables ValuativeRel
open scoped NNReal ENNReal

universe u

section Order

variable {F : Type u} [Field F] [ValuativeRel F] {n : ℕ} (B : BlockShape n)

omit [ValuativeRel F] in
private theorem levi_mul_radical_matrix (ℓ : B.Levi F) (u : B.unipotentRadical F) :
    (B.leviEmbedding F ℓ * u.val.val).val =
      (B.leviEmbedding F ℓ).val + ((radicalLeftScale B ℓ u).val.val.val - 1) := by
  classical
  let X := B.radicalCoordinates F u
  let Y : B.RadicalCoordinates F := fun ij => (ℓ ij.val.1).val * X ij
  let v := (B.radicalCoordinates F).symm X
  let z := (B.radicalCoordinates F).symm Y
  have hv : v = u := (B.radicalCoordinates F).symm_apply_apply u
  change (B.leviEmbedding F ℓ * u.val.val).val = (B.leviEmbedding F ℓ).val + (z.val.val.val - 1)
  rw [← hv]
  have hrow (i : Fin B.length) (a : Fin (B.size i)) (q : Fin n) :
      (B.leviEmbedding F ℓ * v.val.val).val (B.index i a) q =
        ∑ c : Fin (B.size i), (ℓ i).val a c * v.val.val.val (B.index i c) q := by
    rw [Units.val_mul, Matrix.mul_apply, ← B.indexEquiv.sum_comp, Fintype.sum_sigma,
      Fintype.sum_eq_single i]
    · refine Finset.sum_congr rfl fun c _ => ?_
      change (B.leviEmbedding F ℓ).val (B.index i a) (B.index i c) *
        v.val.val.val (B.index i c) q = (ℓ i).val a c * v.val.val.val (B.index i c) q
      rw [B.leviEmbedding_apply_same F ℓ i a c]
    · intro k hk
      exact Finset.sum_eq_zero fun c _ => by
        change (B.leviEmbedding F ℓ).val (B.index i a) (B.index k c) *
          v.val.val.val (B.index k c) q = 0
        rw [B.leviEmbedding_apply_ne F ℓ a c (Ne.symm hk), zero_mul]
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective q
  change (B.leviEmbedding F ℓ * v.val.val).val (B.index i a) (B.index j b) =
    ((B.leviEmbedding F ℓ).val + (z.val.val.val - 1)) (B.index i a) (B.index j b)
  have hne (hij : i ≠ j) : B.index i a ≠ B.index j b := fun he =>
    hij (congrArg Sigma.fst (B.indexEquiv.injective he))
  rw [hrow, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [B.leviEmbedding_apply_ne F ℓ a b hij.ne, ite_eq_right (hne hij.ne), sub_zero, zero_add]
    change (∑ c, (ℓ i).val a c *
        ((B.radicalCoordinates F).symm X).val.val (B.index i c) (B.index j b)) =
      ((B.radicalCoordinates F).symm Y).val.val (B.index i a) (B.index j b)
    simp only [B.radicalCoordinates_symm_apply_upper F _ hij]
    rfl
  · have hi : B.index i a = B.index i b ↔ a = b := by
      change B.indexEquiv ⟨i, a⟩ = B.indexEquiv ⟨i, b⟩ ↔ a = b
      simp
    rw [if_congr hi rfl rfl, B.leviEmbedding_apply_same F ℓ i a b]
    change (∑ c, (ℓ i).val a c *
        ((B.radicalCoordinates F).symm X).val.val (B.index i c) (B.index i b)) =
      (ℓ i).val a b + (((B.radicalCoordinates F).symm Y).val.val (B.index i a) (B.index i b) -
        (if a = b then 1 else 0))
    simp only [B.radicalCoordinates_symm_apply_same F]
    simp [mul_ite]
  · rw [B.leviEmbedding_apply_ne F ℓ a b (Ne.symm hji.ne), ite_eq_right (hne (Ne.symm hji.ne))]
    change (∑ c, (ℓ i).val a c *
        ((B.radicalCoordinates F).symm X).val.val (B.index i c) (B.index j b)) =
      0 + (((B.radicalCoordinates F).symm Y).val.val (B.index i a) (B.index j b) - 0)
    simp only [B.radicalCoordinates_symm_apply_lower F _ hji]
    simp

private theorem inOrd_levi_mul_iff (b : Fin n → ℕ) (ℓ : B.Levi F)
    (u : B.unipotentRadical F) :
    InOrd b (B.leviEmbedding F ℓ * u.val.val).val ↔
      InOrd b (B.leviEmbedding F ℓ).val ∧ InOrd b (radicalLeftScale B ℓ u).val.val.val := by
  classical
  have hOne : InOrd b (1 : Matrix (Fin n) (Fin n) F) := inOrd_one
  constructor
  · intro hx
    let g : B.parabolic F := B.leviInParabolic F ℓ * u.val
    have hg : B.leviProjection F g = ℓ := by
      have hu : B.leviProjection F u.val = 1 := u.property
      simp only [g, map_mul, B.leviProjection_section, hu, mul_one]
    let A (p q : Fin n) := {x : F |
      valuation F x ≤ 1 ∧ (b q < b p → valuation F x < 1)}
    have hA (p q : Fin n) : 0 ∈ A p q := by simp [A]
    have hℓ := BlockDiagonalCoset.leviEmbedding_leviProjection_mem B A hA g hx
    rw [hg] at hℓ
    have hℓ' : InOrd b (B.leviEmbedding F ℓ).val := hℓ
    refine ⟨hℓ', ?_⟩
    rw [levi_mul_radical_matrix] at hx
    convert (hx.add hℓ'.neg).add hOne using 1
    abel
  · rintro ⟨hℓ, hu⟩
    rw [levi_mul_radical_matrix, sub_eq_add_neg]
    exact hℓ.add (hu.add hOne.neg)

private theorem inOrd_permutation_conj_iff (b : Fin n → ℕ) (w : Equiv.Perm (Fin n))
    (x : GeneralLinear n F) :
    InOrd b (permutation n F w * x * (permutation n F w)⁻¹).val ↔
      InOrd (b ∘ w) x.val := by
  have hw (i : Fin n) : w⁻¹ (w i) = i := w.symm_apply_apply i
  have hw' (i : Fin n) : w (w⁻¹ i) = i := w.apply_symm_apply i
  constructor
  · intro h p q
    have h' := h (w p) (w q)
    simpa only [permutation_conjugate_entry, hw, Function.comp_apply] using h'
  · intro h p q
    simpa only [permutation_conjugate_entry, hw', Function.comp_apply] using h (w⁻¹ p) (w⁻¹ q)

omit [ValuativeRel F] in
private theorem determinant_radical (u : B.unipotentRadical F) :
    determinant u.val.val = 1 := by
  apply Units.ext
  change u.val.val.val.det = 1
  rw [← (B.radicalCoordinates F).symm_apply_apply u]
  exact B.det_radicalMatrix F _

/-- The radical lattice obtained by intersecting the radical with the conjugated parahoric. -/
def parahoricRadicalIntersection (C : BlockShape n) (w : Equiv.Perm (Fin n)) :
    Set (B.unipotentRadical F) :=
  {u | permutation n F w * u.val.val * (permutation n F w)⁻¹ ∈ J0 F (blkOf C)}

private theorem mem_parahoricOrderSlice_permutation_mul_iff (C : BlockShape n)
    (w : Equiv.Perm (Fin n)) (a : Fˣ) (ℓ : B.Levi F) (u : B.unipotentRadical F) :
    permutation n F w * (B.leviEmbedding F ℓ * u.val.val) * (permutation n F w)⁻¹ ∈
        parahoricOrderSlice C a ↔
      permutation n F w * B.leviEmbedding F ℓ * (permutation n F w)⁻¹ ∈
        parahoricOrderSlice C a ∧ radicalLeftScale B ℓ u ∈ parahoricRadicalIntersection B C w := by
  let r := permutation n F w
  have hdet (x : GeneralLinear n F) : determinant (r * x * r⁻¹) = determinant x := by
    rw [map_mul, map_mul, map_inv, mul_comm (determinant r) (determinant x),
      mul_assoc, mul_inv_cancel, mul_one]
  have huv : valuation F (r * (radicalLeftScale B ℓ u).val.val * r⁻¹).val.det = 1 := by
    change valuation F (determinant (r * (radicalLeftScale B ℓ u).val.val * r⁻¹) : F) = 1
    rw [hdet, determinant_radical, Units.val_one, map_one]
  change (InOrd (blkOf C) (r * (B.leviEmbedding F ℓ * u.val.val) * r⁻¹).val ∧
      valuation F (determinant (r * (B.leviEmbedding F ℓ * u.val.val) * r⁻¹) : F) =
        valuation F (a : F)) ↔
    (InOrd (blkOf C) (r * B.leviEmbedding F ℓ * r⁻¹).val ∧
      valuation F (determinant (r * B.leviEmbedding F ℓ * r⁻¹) : F) = valuation F (a : F)) ∧
    r * (radicalLeftScale B ℓ u).val.val * r⁻¹ ∈ J0 F (blkOf C)
  simp only [hdet, map_mul, determinant_radical, mul_one]
  rw [CyclicInductionLieParahoricShift.mem_J0_iff_inOrd _ huv]
  dsimp only [r]
  simp only [inOrd_permutation_conj_iff, inOrd_levi_mul_iff B]
  tauto

end Order

section Integral

open Classical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (B : BlockShape (m + 1))
  [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]

/-- The half modulus times the reciprocal determinant of upper-block left multiplication. -/
def parahoricOrderSliceLeviWeight (ℓ : B.Levi F) : ℂ :=
  ((LocalFieldData.ofInstances F).leviHalfModulus B ℓ : ℂ) *
    (((radicalLeftDeterminantAbs B ℓ)⁻¹ : ℝ≥0) : ℝ)

/-- After conjugating the slice by a permutation, the un-averaged constant term
on the Levi includes the volume of the corresponding radical lattice. -/
def ParahoricOrderSliceRadicalTermStatement : Prop :=
  ∀ {π : 𝒪[F]} (_hπ : Irreducible π) (C : BlockShape (m + 1))
    (w : Equiv.Perm (Fin (m + 1))) (a : Fˣ) (ℓ : B.Levi F),
    let r := permutation (m + 1) F w
    radicalConstantTerm F B (conj F r⁻¹ (parahoricOrderSliceTest C a)) ℓ =
      if r * B.leviEmbedding F ℓ * r⁻¹ ∈ parahoricOrderSlice C a then
        ((J0 F (blkOf C)).relIndex (standardMaximalCompact F (m + 1)) : ℂ) *
          ((standardRadicalHaar F B).real (parahoricRadicalIntersection B C w) : ℂ) *
          parahoricOrderSliceLeviWeight B ℓ
      else 0

theorem parahoricOrderSliceRadicalTerm :
    ParahoricOrderSliceRadicalTermStatement (F := F) B := by
  intro π hπ C w a ℓ
  let r := permutation (m + 1) F w
  let L := radicalLeftScale B ℓ
  let S := parahoricRadicalIntersection (F := F) B C w
  let μ := standardRadicalHaar F B
  let c : ℂ := ((J0 F (blkOf C)).relIndex (standardMaximalCompact F (m + 1)) : ℂ)
  have hL : Measurable L := (continuous_radicalLeftScale B ℓ).measurable
  have hS : MeasurableSet S := by
    have hJ : IsOpen (J0 F (blkOf C) : Set (GeneralLinear (m + 1) F)) :=
      isOpen_J0_blk hπ C
    exact (hJ.preimage ((continuous_const.mul
      (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const)).measurableSet
  have hfun (u : B.unipotentRadical F) :
      conj F r⁻¹ (parahoricOrderSliceTest C a) (B.leviEmbedding F ℓ * u.val.val) =
        if r * B.leviEmbedding F ℓ * r⁻¹ ∈ parahoricOrderSlice C a ∧ L u ∈ S then c else 0 := by
    rw [conj_apply, inv_inv, parahoricOrderSliceTest_apply]
    exact if_congr (mem_parahoricOrderSlice_permutation_mul_iff B C w a ℓ u) rfl rfl
  dsimp only
  rw [radicalConstantTerm_apply]
  by_cases hℓ : r * B.leviEmbedding F ℓ * r⁻¹ ∈ parahoricOrderSlice C a
  · rw [ite_eq_left hℓ]
    have he : (fun u : B.unipotentRadical F =>
        conj F r⁻¹ (parahoricOrderSliceTest C a) (B.leviEmbedding F ℓ * u.val.val)) =
          (L ⁻¹' S).indicator (fun _ => c) := by
      funext u
      simp only [hfun, hℓ, true_and, Set.indicator_apply, Set.mem_preimage]
    have hm : μ.real (L ⁻¹' S) =
        (((radicalLeftDeterminantAbs B ℓ)⁻¹ : ℝ≥0) : ℝ) * μ.real S := by
      change (μ (L ⁻¹' S)).toReal = _ * (μ S).toReal
      rw [← Measure.map_apply hL hS, map_radicalLeftScale B ℓ μ]
      change (((((radicalLeftDeterminantAbs B ℓ)⁻¹ : ℝ≥0) : ℝ≥0∞) * μ S)).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [he, integral_indicator_const c (hS.preimage hL)]
    change _ * (μ.real (L ⁻¹' S) • c) = c * (μ.real S : ℂ) * _
    rw [hm, Complex.real_smul, Complex.ofReal_mul, parahoricOrderSliceLeviWeight]
    ring
  · rw [ite_eq_right hℓ]
    have he : (fun u : B.unipotentRadical F =>
        conj F r⁻¹ (parahoricOrderSliceTest C a) (B.leviEmbedding F ℓ * u.val.val)) = 0 := by
      funext u
      simp only [hfun, hℓ, false_and, ite_false, Pi.zero_apply]
    rw [he]
    change _ * (∫ _ : B.unipotentRadical F, (0 : ℂ) ∂μ) = 0
    rw [integral_zero, mul_zero]

end Integral

end Langlands.BaseChange
