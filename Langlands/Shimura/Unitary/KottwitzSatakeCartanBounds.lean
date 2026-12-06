import Langlands.Group.GL.CartanProof
import Langlands.Shimura.Satake.ChartTriangular
import Langlands.Shimura.Unitary.KottwitzSatakeCartanReduction
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! # Cartan triangularity on geometric cocharacters -/

noncomputable section

open scoped Classical NNReal

set_option autoImplicit false

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open NumberField KottwitzUnramified KottwitzDual SatakeAlgebra
open GeneralLinear.Cartan

variable {E : Type u} [Field E] {n : ℕ}

/-- Dominance on the geometric cocharacters, with equal multiplier and equal
total at each CM-section label. -/
def cocharacterDominanceLE (a b : Cocharacter E n) : Prop :=
  a.1 = b.1 ∧ (∀ τ, ∑ i, a.2 τ i = ∑ i, b.2 τ i) ∧
    ∀ τ j, j ≤ n → suffixSum (b.2 τ) j ≤ suffixSum (a.2 τ) j

theorem cocharacterDominanceLE_refl (a : Cocharacter E n) : cocharacterDominanceLE a a :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => le_rfl⟩

theorem cocharacterDominanceLE_trans (a b d : Cocharacter E n)
    (hab : cocharacterDominanceLE a b) (hbd : cocharacterDominanceLE b d) :
    cocharacterDominanceLE a d :=
  ⟨hab.1.trans hbd.1, fun τ => (hab.2.1 τ).trans (hbd.2.1 τ),
    fun τ j hj => (hbd.2.2 τ j hj).trans (hab.2.2 τ j hj)⟩

theorem cocharacterDominanceLE_antisymm (a b : Cocharacter E n)
    (hab : cocharacterDominanceLE a b) (hba : cocharacterDominanceLE b a) : a = b :=
  Prod.ext hab.1 (funext fun τ =>
    KottwitzUnramified.Satake.eq_of_suffixSum_eq fun j hj =>
      (hba.2.2 τ j hj).antisymm (hab.2.2 τ j hj))

variable [NumberField E] in
/-- The dominant fixed part of a lower set is finite. -/
theorem finite_dominantFixed_le (γ : CMPerm (E →+* ℝ)) (b : Cocharacter E n) :
    {a | a ∈ dominantFixedCocharacters γ ∧ cocharacterDominanceLE a b}.Finite := by
  let lo (τ : E →+* ℝ) (i : Fin n) : ℤ := b.2 τ ⟨n - 1, by have := i.isLt; omega⟩
  let hi (τ : E →+* ℝ) (i : Fin n) : ℤ := (∑ j, b.2 τ j) - ((n : ℤ) - 1) * lo τ i
  let s := {a | a ∈ dominantFixedCocharacters γ ∧ cocharacterDominanceLE a b}
  have hbox (a : Cocharacter E n) (ha : a ∈ s) :
      a.2 ∈ Set.univ.pi (fun τ => Set.univ.pi fun i => Set.Icc (lo τ i) (hi τ i)) := by
    obtain ⟨⟨hdom, _⟩, hle⟩ := ha
    have hlo (τ : E →+* ℝ) (i : Fin n) : lo τ i ≤ a.2 τ i := by
      have hn : 0 < n := by have := i.isLt; omega
      have h := hle.2.2 τ 1 (by omega)
      simp only [KottwitzUnramified.Satake.suffixSum_one _ hn] at h
      exact h.trans (hdom τ (Fin.le_iff_val_le_val.mpr (by have := i.isLt; simp; omega)))
    refine Set.mem_univ_pi.mpr fun τ => Set.mem_univ_pi.mpr fun i => ⟨hlo τ i, ?_⟩
    have hcard : ((Finset.univ.erase i).card : ℤ) = (n : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have := i.isLt
      omega
    have hrest : ((n : ℤ) - 1) * lo τ i ≤ ∑ j ∈ Finset.univ.erase i, a.2 τ j := by
      rw [← hcard, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ (fun j _ => hlo τ j)
    have hsum := Finset.add_sum_erase Finset.univ (a.2 τ) (Finset.mem_univ i)
    have htot := hle.2.1 τ
    dsimp [hi]
    linarith
  apply Set.Finite.of_finite_image (f := Prod.snd) (s := s)
  · exact (Set.Finite.pi fun τ => Set.Finite.pi fun i =>
      Set.finite_Icc (lo τ i) (hi τ i)).subset (by
        rintro _ ⟨a, ha, rfl⟩
        exact hbox a ha)
  · intro a ha b hb he
    exact Prod.ext (ha.2.1.trans hb.2.1.symm) he

variable {K : Type v} {A : Type w} [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}

local notation "G" => σ.rationalInvolution.Points S
local notation "F" => PadicAlgCl p
local notation "vₚ" => (NormedField.valuation (K := PadicAlgCl p))

private theorem valuation_integral {x : F} (hx : x ∈ geometricIntegers p) :
    x ∈ (vₚ).integer :=
  ((vₚ).mem_integer_iff x).mpr ((mem_geometricIntegers_iff_norm_le_one x).mp hx)

private theorem valuation_det_level {g : G} (hg : g ∈ integralLevel C e)
    (i : K →+* ℂ) : vₚ (pointMatrices C e g i).det = 1 := by
  obtain ⟨h, hinv⟩ := (mem_integralLevel_iff C e g).mp hg
  have h₁ := ((vₚ).mem_integer_iff _).mp
    (det_mem_integer (v := vₚ) _ fun a b => valuation_integral (h i a b))
  have h₂ := ((vₚ).mem_integer_iff _).mp
    (det_mem_integer (v := vₚ) _ fun a b => valuation_integral (hinv i a b))
  have hprod : vₚ (pointMatrices C e g i).det * vₚ (pointMatrices C e g⁻¹ i).det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, pointMatrices_mul_inv, Matrix.det_one, map_one]
  exact h₁.antisymm (by simpa only [hprod, mul_one] using
    (mul_le_mul_of_nonneg_left h₂
      (zero_le : 0 ≤ vₚ (pointMatrices C e g i).det)))

private theorem valuation_minor_of_upper {X : Matrix (Fin n) (Fin n) F}
    (hX : X.BlockTriangular id) {a : Fin n → ℤ}
    (hdiag : ∀ i, X i i = (p : F) ^ a i) (k : ℕ) :
    vₚ (X.submatrix (tailIndex n k) (tailIndex n k)).det = vₚ (p : F) ^ tailSum a k := by
  have hup : (X.submatrix (tailIndex n k) (tailIndex n k)).BlockTriangular id := by
    intro i j hij
    apply hX
    change (tailIndex n k j).val < (tailIndex n k i).val
    simpa [tailIndex] using hij
  rw [Matrix.det_of_isUpperTriangular hup, map_prod]
  simp only [Matrix.submatrix_apply, hdiag, map_zpow₀]
  rw [prod_zpow_eq _ ((map_ne_zero vₚ).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)),
    sum_tailIndex]

private theorem labelledExponent_section (d : Cocharacter E n) (τ : E →+* ℝ) (i : Fin n) :
    labelledExponent hΦ d (cmFactorEmbeddingEquiv Φ hΦ (τ, true)) i = d.2 τ i := by
  simp only [labelledExponent, Equiv.symm_apply_apply, cocharExtend, ite_true]

/-- Multiplication of a dominant diagonal point on both sides by level elements
can only lower its Iwasawa exponent in the dominance order. -/
theorem IwasawaExponents.cocharacterDominanceLE_of_level_mul
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e (integralLevel C e))
    {b : Cocharacter E n} (hb : IsDominantCocharacter b)
    {t k : G} (ht : IsCocharacterPoint hΦ C e b t) (hk : k ∈ integralLevel C e)
    (hn : 0 < n) :
    cocharacterDominanceLE (I.exponent (↑(k * t) : G ⧸ integralLevel C e)) b := by
  let q : G ⧸ integralLevel C e := ↑(k * t)
  let a := I.exponent q
  obtain ⟨s, u, hs, hu, he⟩ := (I.exponent_spec q a).mp rfl
  let k₂ := (k * t)⁻¹ * (s * u)
  have hk₂ : k₂ ∈ integralLevel C e := QuotientGroup.eq.mp he
  have heq : k * t * k₂ = s * u := by
    dsimp [k₂]
    group
  have htri (i : K →+* ℂ) : (pointMatrices C e (s * u) i).BlockTriangular id := by
    obtain ⟨x, rfl⟩ := (cmFactorEmbeddingEquiv Φ hΦ).surjective i
    rw [pointMatrices_mul, hs.2 x]
    intro j l hjl
    rw [Matrix.diagonal_mul, hu.2.2 _ j l (show l < j from hjl), mul_zero]
  have hdiag (i : K →+* ℂ) (j : Fin n) :
      pointMatrices C e (s * u) i j j = (p : F) ^ labelledExponent hΦ a i j := by
    obtain ⟨x, rfl⟩ := (cmFactorEmbeddingEquiv Φ hΦ).surjective i
    rw [pointMatrices_mul, hs.2 x, Matrix.diagonal_mul, hu.2.1, mul_one,
      labelledExponent, Equiv.symm_apply_apply]
  have ht' (i : K →+* ℂ) :
      pointMatrices C e t i = Matrix.diagonal (fun j => (p : F) ^ labelledExponent hΦ b i j) := by
    simpa only [Equiv.apply_symm_apply, labelledExponent] using
      ht.2 ((cmFactorEmbeddingEquiv Φ hΦ).symm i)
  have hyd (i : K →+* ℂ) : pointMatrices C e (s * u) i =
      pointMatrices C e k i * pointMatrices C e t i * pointMatrices C e k₂ i := by
    rw [← heq, pointMatrices_mul, pointMatrices_mul]
  have hpv : 0 < vₚ (p : F) ∧ vₚ (p : F) < 1 := prime_norm_pos_lt_one
  have htots (i : K →+* ℂ) : ∑ j, labelledExponent hΦ a i j = ∑ j, labelledExponent hΦ b i j := by
    have h := congrArg (fun M => vₚ M.det) (hyd i)
    rw [Matrix.det_of_isUpperTriangular (htri i), Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
      valuation_det_level hk i, valuation_det_level hk₂ i, one_mul, mul_one,
      ht' i, Matrix.det_diagonal, map_prod, map_prod] at h
    simp only [hdiag, map_zpow₀, prod_zpow_eq _ hpv.1.ne'] at h
    exact zpow_right_injective₀ hpv.1 hpv.2.ne h
  have hmult : a.1 = b.1 := by
    obtain ⟨i⟩ : Nonempty (K →+* ℂ) := inferInstance
    have sum_pair (d : Cocharacter E n) :
        (∑ j, labelledExponent hΦ d i j) +
          (∑ j, labelledExponent hΦ d (ComplexEmbedding.conjugate i) j) = (n : ℤ) * d.1 := by
      rw [← Equiv.sum_comp Fin.revPerm (labelledExponent hΦ d (ComplexEmbedding.conjugate i)),
        ← Finset.sum_add_distrib]
      simp [labelledExponent_conj]
    apply mul_left_cancel₀ (a := (n : ℤ)) (by exact_mod_cast hn.ne')
    rw [← sum_pair a, ← sum_pair b, htots i, htots (ComplexEmbedding.conjugate i)]
  refine ⟨hmult, fun τ => ?_, fun τ j hj => ?_⟩
  · simpa only [labelledExponent_section] using htots (cmFactorEmbeddingEquiv Φ hΦ (τ, true))
  · let i := cmFactorEmbeddingEquiv Φ hΦ (τ, true)
    let m := n - j
    let π : Fˣ := Units.mk0 (p : F) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hb' : Antitone (labelledExponent hΦ b i) := by
      intro x y hxy
      simpa only [i, labelledExponent_section] using hb τ hxy
    have hϖ : vₚ (π : F) < 1 := hpv.2
    have hPt : (GeneralLinear.Iwasawa.torus π (labelledExponent hΦ b i)).val =
        pointMatrices C e t i := by
      rw [ht' i, GeneralLinear.Iwasawa.torus_val]
      simp [π, Units.val_zpow_eq_zpow_val]
    have hP (x y : Fin n) : pointMatrices C e k i x y ∈ (vₚ).integer :=
      valuation_integral ((mem_integralLevel_iff C e k).mp hk |>.1 i x y)
    have hQ (x y : Fin n) : pointMatrices C e k₂ i x y ∈ (vₚ).integer :=
      valuation_integral ((mem_integralLevel_iff C e k₂).mp hk₂ |>.1 i x y)
    have hbound := minor_mul_right_le hQ
      (minor_mul_left_le hP (minor_torus_le hϖ hb' m)) (tailIndex n m) (tailIndex n m)
    rw [hPt, ← hyd i, valuation_minor_of_upper (htri i) (hdiag i) m] at hbound
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ hpv.1 hpv.2).mp hbound
    simpa only [tailSum, suffixSum, m, i, labelledExponent_section] using h

end Langlands.Shimura.KottwitzLocal
