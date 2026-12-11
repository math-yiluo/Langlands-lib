import Langlands.Algebra.HarishChandra.BorelIndependence
import Langlands.Algebra.HarishChandra.SplitCartanVerma
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Module.Submodule.Union

/-! # Cartan subalgebras through an element, and dominant real-regular elements

* `exists_isCartanSubalgebra_mem`: in a finite-dimensional Lie algebra over an infinite field,
  an element `x` with `ker (ad x)² = ker (ad x)` lies in a Cartan subalgebra, namely the image
  of a Cartan subalgebra of the centralizer of `x`.
* `exists_isRealRegular_dominant`: for a split Cartan subalgebra `𝔥` of a finite-dimensional
  complex Lie algebra and `H₀ ∈ 𝔥` there is a real-regular `Y ∈ 𝔥` such that every root with
  positive real part at `Y` has nonnegative real part at `H₀`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

open LieModule

universe v

section Centralizer

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]

variable (K) in
/-- The centralizer `{y | ⁅x, y⁆ = 0}` of an element `x`, as a Lie subalgebra. -/
def lieCentralizerOf (x : L) : LieSubalgebra K L where
  carrier := {y | ⁅x, y⁆ = 0}
  zero_mem' := lie_zero x
  add_mem' {y z} hy hz := by
    have hy' : ⁅x, y⁆ = 0 := hy
    have hz' : ⁅x, z⁆ = 0 := hz
    change ⁅x, y + z⁆ = 0
    rw [lie_add, hy', hz', add_zero]
  smul_mem' c y hy := by
    have hy' : ⁅x, y⁆ = 0 := hy
    change ⁅x, c • y⁆ = 0
    rw [lie_smul, hy', smul_zero]
  lie_mem' {y z} hy hz := by
    have hy' : ⁅x, y⁆ = 0 := hy
    have hz' : ⁅x, z⁆ = 0 := hz
    change ⁅x, ⁅y, z⁆⁆ = 0
    rw [leibniz_lie, hy', hz', zero_lie, lie_zero, add_zero]

theorem mem_lieCentralizerOf {x y : L} : y ∈ lieCentralizerOf K x ↔ ⁅x, y⁆ = 0 := Iff.rfl

/-- **A Cartan subalgebra through an element.** In a finite-dimensional Lie algebra over an
infinite field, an element `x` such that `⁅x, ⁅x, y⁆⁆ = 0` implies `⁅x, y⁆ = 0` lies in a
Cartan subalgebra: a Cartan subalgebra `𝔟` of the centralizer `𝔠` of `x` contains the central
element `x` of `𝔠`, and its image is self-normalizing in `L` because an element normalizing it
satisfies `⁅x, ⁅x, y⁆⁆ = 0`, hence lies in `𝔠`. -/
theorem exists_isCartanSubalgebra_mem [Infinite K] [FiniteDimensional K L] (x : L)
    (hker : ∀ y : L, ⁅x, ⁅x, y⁆⁆ = 0 → ⁅x, y⁆ = 0) :
    ∃ t : LieSubalgebra K L, t.IsCartanSubalgebra ∧ x ∈ t := by
  let C := lieCentralizerOf K x
  obtain ⟨U, hU⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := C)
  let b := LieSubalgebra.engel K U
  let t := b.map C.incl
  have hb : b.IsCartanSubalgebra := hU
  have htC : t ≤ C := fun _ ⟨Y, _, he⟩ => he ▸ Y.property
  have hxC : x ∈ C := lie_self x
  have ht : x ∈ t := by
    refine ⟨⟨x, hxC⟩, ?_, rfl⟩
    rw [← hb.self_normalizing]
    apply (b.mem_normalizer_iff' _).mpr
    intro Y _
    have he : ⁅Y, (⟨x, hxC⟩ : C)⁆ = 0 := by
      apply Subtype.ext
      change ⁅(Y : L), x⁆ = 0
      rw [← lie_skew, mem_lieCentralizerOf.mp Y.property, neg_zero]
    rw [he]
    exact b.zero_mem
  refine ⟨t, ⟨?_, ?_⟩, ht⟩
  · exact (b.equivMapOfInjective C.incl Subtype.val_injective).nilpotent_iff_equiv_nilpotent.mp
      hb.nilpotent
  · apply le_antisymm ?_ t.le_normalizer
    intro Y hY
    have hYC : Y ∈ C := by
      apply mem_lieCentralizerOf.mpr
      apply hker Y
      exact mem_lieCentralizerOf.mp (htC ((t.mem_normalizer_iff' Y).mp hY x ht))
    let Yc : C := ⟨Y, hYC⟩
    have hYb : Yc ∈ b.normalizer := by
      apply (b.mem_normalizer_iff' Yc).mpr
      intro X hX
      obtain ⟨Z, hZ, he⟩ := (t.mem_normalizer_iff' Y).mp hY (X : L) ⟨X, hX, rfl⟩
      have hEq : Z = ⁅X, Yc⁆ := Subtype.ext he
      exact hEq ▸ hZ
    exact ⟨Yc, hb.self_normalizing ▸ hYb, rfl⟩

end Centralizer

section Dominant

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L}

/-- **A real-regular element dominant for `H₀`.** For a split Cartan subalgebra `𝔥` and
`H₀ ∈ 𝔥` there is a real-regular `Y ∈ 𝔥` such that every root `χ` with `Re χ(Y) > 0` has
`Re χ(H₀) ≥ 0`: take `Y = Y₁ + t H₀` with `Y₁` real-regular (avoiding the finitely many real
hyperplanes `Re χ = 0`) and `t > 0` large. -/
theorem exists_isRealRegular_dominant (hC : IsSplitCartan H) (H₀ : H) :
    ∃ Y : H, IsRealRegular H Y ∧ ∀ χ : H → ℂ, weightSpace L χ ≠ ⊥ → 0 < (χ Y).re →
      0 ≤ (χ H₀).re := by
  classical
  obtain ⟨B⟩ := hC.nonempty_weightBasis
  -- a real-regular element, avoiding finitely many real hyperplanes
  let ι := {a : Fin B.n // ⇑(B.w a) ≠ 0}
  let reW : Fin B.n → H →ₗ[ℝ] ℝ := fun a =>
    Complex.reLm ∘ₗ ((B.w a).restrictScalars ℝ)
  have hreW : ∀ a (h : H), reW a h = (B.w a h).re := fun _ _ => rfl
  let p : ι → Submodule ℝ H := fun a => LinearMap.ker (reW a.1)
  have hp : ∀ a, p a ≠ ⊤ := by
    intro a htop
    obtain ⟨h, hh⟩ := Function.ne_iff.mp a.2
    have hmem : ((starRingEnd ℂ) (B.w a.1 h)) • h ∈ p a := htop ▸ Submodule.mem_top
    have h0 : reW a.1 (((starRingEnd ℂ) (B.w a.1 h)) • h) = 0 := hmem
    rw [hreW, map_smul, smul_eq_mul, mul_comm, Complex.mul_conj] at h0
    have h1 : Complex.normSq (B.w a.1 h) = 0 := by exact_mod_cast h0
    exact hh (Complex.normSq_eq_zero.mp h1)
  obtain ⟨Y₁, hY₁⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  have hY₁' : ∀ a, ⇑(B.w a) ≠ 0 → (B.w a Y₁).re ≠ 0 := fun a ha h0 => hY₁ ⟨a, ha⟩ h0
  -- the shift
  set s : Fin B.n → ℝ := fun a => (B.w a Y₁).re with hs
  set r : Fin B.n → ℝ := fun a => (B.w a H₀).re with hr
  set T : ℝ := ∑ a, |s a| / |r a| with hT
  set t : ℝ := 1 + T with ht
  have hTnn : 0 ≤ T := Finset.sum_nonneg fun a _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hkey : ∀ a, r a ≠ 0 → |s a| < t * |r a| := by
    intro a ha
    have hra : 0 < |r a| := abs_pos.mpr ha
    have h1 : |s a| / |r a| ≤ T :=
      Finset.single_le_sum (f := fun a => |s a| / |r a|)
        (fun b _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ a)
    have h2 : |s a| = |s a| / |r a| * |r a| := by field_simp
    rw [ht, add_mul, one_mul]
    nlinarith
  let Y : H := Y₁ + ((t : ℂ)) • H₀
  have hYre : ∀ a, (B.w a Y).re = s a + t * r a := by
    intro a
    rw [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  have hsign : ∀ a, 0 < (B.w a Y).re → 0 ≤ r a := by
    intro a hpos
    by_contra hneg
    push Not at hneg
    have h := hkey a hneg.ne
    rw [hYre, abs_of_neg hneg] at *
    have := le_abs_self (s a)
    nlinarith
  refine ⟨Y, ?_, ?_⟩
  · rw [B.isRealRegular_iff]
    intro a ha
    rw [hYre]
    by_cases hra : r a = 0
    · rw [hra, mul_zero, add_zero]
      exact hY₁' a ha
    · have h := hkey a hra
      rcases lt_or_gt_of_ne hra with hneg | hpos
      · rw [abs_of_neg hneg] at h
        have := le_abs_self (s a)
        intro h0
        nlinarith
      · rw [abs_of_pos hpos] at h
        have := neg_abs_le (s a)
        intro h0
        nlinarith
  · intro χ hχ hpos
    obtain ⟨a, rfl⟩ := B.exists_index hχ
    exact hsign a hpos

end Dominant

end Langlands.Algebra.HarishChandra
