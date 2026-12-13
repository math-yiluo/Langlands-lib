import Langlands.AbelianScheme.ComplexRiemannStatement
import Langlands.Global.CMType
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Trace.Basic

/-! # The ring of integers lattice of a CM type -/

noncomputable section

open NumberField Module
open scoped ComplexConjugate

namespace Langlands.AbelianScheme.CM

variable {L : Type} [Field L] [NumberField L] [IsCMField L] (Φ : Global.CMType L)

abbrev degree := Fintype.card {σ : L →+* ℂ // σ ∈ Φ}

def index : Fin (degree Φ) ≃ {σ : L →+* ℂ // σ ∈ Φ} := (Fintype.equivFin _).symm

def emb (i : Fin (degree Φ)) : L →+* ℂ := (index Φ i).val

/-- The diagonal map of the full order in the coordinates selected by the type. -/
def diagonal : 𝓞 L →+* (Fin (degree Φ) → ℂ) :=
  RingHom.pi fun i => (emb Φ i).comp (algebraMap (𝓞 L) L)

theorem diagonal_apply (x : 𝓞 L) (i : Fin (degree Φ)) :
    diagonal Φ x i = emb Φ i x := rfl

private theorem degree_pos : 0 < degree Φ := by
  have h : 2 * degree Φ = finrank ℚ L := Φ.two_mul_card
  have := finrank_pos (R := ℚ) (M := L)
  omega

theorem diagonal_injective : Function.Injective (diagonal Φ) := by
  intro x y he
  let i : Fin (degree Φ) := ⟨0, degree_pos Φ⟩
  exact Subtype.ext ((emb Φ i).injective (congrFun he i))

def lattice : Submodule ℤ (Fin (degree Φ) → ℂ) :=
  LinearMap.range (diagonal Φ).toIntAlgHom.toLinearMap

private theorem bounded (x : 𝓞 L) (hx : ‖diagonal Φ x‖ ≤ 1) (σ : L →+* ℂ) : ‖σ x‖ ≤ 1 := by
  have h (τ : L →+* ℂ) (ht : τ ∈ Φ) : ‖τ x‖ ≤ 1 := by
    obtain ⟨i, hi⟩ := (index Φ).surjective ⟨τ, ht⟩
    have he : emb Φ i = τ := congrArg Subtype.val hi
    rw [← he, ← diagonal_apply]
    exact le_trans (norm_le_pi_norm _ _) hx
  rcases Φ.mem_or_conjugate_mem σ with hs | hs
  · exact h σ hs
  · simpa only [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj] using h _ hs

instance discrete : DiscreteTopology (lattice Φ) := by
  let e := LinearEquiv.ofInjective (diagonal Φ).toIntAlgHom.toLinearMap (diagonal_injective Φ)
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    (isOpen_singleton_of_finite_mem_nhds _ (Metric.ball_mem_nhds _ zero_lt_one) ?_)
  let f : lattice Φ → L := fun x => (e.symm x : L)
  have hf : Function.Injective f := fun _ _ h => e.symm.injective (Subtype.ext h)
  apply Set.Finite.of_finite_image (f := f) _ hf.injOn
  apply (Embeddings.finite_of_norm_le L ℂ 1).subset
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨RingOfIntegers.isIntegral_coe _, bounded Φ (e.symm x) ?_⟩
  have he : diagonal Φ (e.symm x) = (x : Fin (degree Φ) → ℂ) :=
    congrArg Subtype.val (e.apply_symm_apply x)
  rw [he]
  exact (mem_ball_zero_iff.mp hx).le

instance full : IsZLattice ℝ (lattice Φ) := by
  let e := LinearEquiv.ofInjective (diagonal Φ).toIntAlgHom.toLinearMap (diagonal_injective Φ)
  have hr : finrank ℤ (lattice Φ) = finrank ℚ L := e.finrank_eq.symm.trans (RingOfIntegers.rank L)
  have hd : finrank ℝ (Fin (degree Φ) → ℂ) = finrank ℚ L := by
    rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_fin_fun]
    exact Φ.two_mul_card
  constructor
  apply Submodule.eq_top_of_finrank_eq
  have hs : Submodule.span ℤ (lattice Φ : Set (Fin (degree Φ) → ℂ)) = lattice Φ :=
    Submodule.span_eq _
  have H := Real.finrank_eq_int_finrank_of_discrete (s := (lattice Φ : Set (Fin (degree Φ) → ℂ)))
    (by rw [hs]; infer_instance)
  unfold Set.finrank at H
  rw [H, hs, hr, hd]

/-- Every lattice in complex coordinate space contains a vector with all imaginary
parts positive, by rounding a sufficiently high imaginary vector. -/
private theorem exists_im_pos {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : ∃ v ∈ Λ, ∀ i, 0 < (v i).im := by
  let := ZLattice.module_free ℝ Λ
  let := ZLattice.module_finite ℝ Λ
  let b := Free.chooseBasis ℤ Λ
  let u := b.ofZLatticeBasis ℝ
  let C := ∑ i, ‖u i‖
  let z : Fin d → ℂ := fun _ => (C + 1 : ℝ) * Complex.I
  let v := ZSpan.floor u z
  refine ⟨v, ?_, fun i => ?_⟩
  · exact (b.ofZLatticeBasis_span ℝ).le v.property
  · have h : (z i - v.val i).im ≤ C :=
      (Complex.im_le_norm _).trans ((norm_le_pi_norm (ZSpan.fract u z) i).trans (ZSpan.norm_fract_le u z))
    simp only [Complex.sub_im, z, Complex.mul_I_im, Complex.ofReal_re] at h
    linarith

theorem exists_positive : ∃ a : 𝓞 L, ∀ i, 0 < (emb Φ i a).im := by
  obtain ⟨v, ⟨a, rfl⟩, ha⟩ := exists_im_pos (lattice Φ)
  exact ⟨a, ha⟩

open IsCMField

private theorem trace_sum (x : L) :
    algebraMap ℚ ℂ (Algebra.trace ℚ L x) =
      ∑ i, (emb Φ i x + conj (emb Φ i x)) := by
  let f : Fin (degree Φ) ⊕ Fin (degree Φ) → (L →+* ℂ) :=
    Sum.elim (emb Φ) (ComplexEmbedding.conjugate ∘ emb Φ)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro σ
      rcases Φ.mem_or_conjugate_mem σ with h | h
      · obtain ⟨i, hi⟩ := (index Φ).surjective ⟨σ, h⟩
        exact ⟨Sum.inl i, congrArg Subtype.val hi⟩
      · obtain ⟨i, hi⟩ := (index Φ).surjective ⟨_, h⟩
        have he : emb Φ i = ComplexEmbedding.conjugate σ := congrArg Subtype.val hi
        exact ⟨Sum.inr i, (congrArg ComplexEmbedding.conjugate he).trans
          (ComplexEmbedding.involutive_conjugate L σ)⟩
    · rw [Fintype.card_sum, Fintype.card_fin, Embeddings.card, ← two_mul]
      exact Φ.two_mul_card
  let e := (Equiv.ofBijective f hf).trans (RingHom.equivRatAlgHom L ℂ)
  rw [trace_eq_sum_embeddings ℂ, ← Equiv.sum_comp e (fun σ => σ x),
    Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

/-- Weighted sum of the standard alternating area forms. -/
def area {d : ℕ} (w : Fin d → ℝ) : LinearMap.BilinForm ℝ (Fin d → ℂ) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, w i * ((x i).re * (y i).im - (x i).im * (y i).re))
    (by intros; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; simp; ring)
    (by intros; rw [smul_eq_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; simp; ring)
    (by intros; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; simp; ring)
    (by intros; rw [smul_eq_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; simp; ring)

private theorem area_integral (a x y : 𝓞 L) :
    ∃ n : ℤ, (n : ℝ) = area (fun i => 4 * (emb Φ i a).im) (diagonal Φ x) (diagonal Φ y) := by
  let t : L := (a - complexConj L a) * x * complexConj L y
  have hc (z : 𝓞 L) : IsIntegral ℤ (complexConj L z) :=
    (RingOfIntegers.isIntegral_coe z).map (complexConj L).toRingEquiv.toRingHom.toIntAlgHom
  have ht : IsIntegral ℤ t :=
    (((RingOfIntegers.isIntegral_coe a).sub (hc a)).mul (RingOfIntegers.isIntegral_coe x)).mul (hc y)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_trace (L := ℚ) ht)
  refine ⟨n, ?_⟩
  calc
    (n : ℝ) = (algebraMap ℚ ℂ (Algebra.trace ℚ L t)).re := by rw [← hn]; simp
    _ = _ := by
      rw [trace_sum Φ, Complex.re_sum]
      unfold area
      rw [LinearMap.mk₂_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [t, map_mul, map_sub, complexEmbedding_complexConj, Complex.add_re,
        Complex.conj_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_im, diagonal_apply]
      ring

private theorem area_positive {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (x : Fin d → ℂ) (hx : x ≠ 0) : 0 < area w x (Complex.I • x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have he : area w x (Complex.I • x) = ∑ j, w j * Complex.normSq (x j) := by
    simp [area, Complex.normSq_apply]
  rw [he]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (Complex.normSq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (Complex.normSq_pos.mpr hi)⟩

/-- The diagonal lattice admits an integral Riemann form for every type. -/
theorem riemann : Nonempty (ComplexRiemannForm (lattice Φ)) := by
  obtain ⟨a, ha⟩ := exists_positive Φ
  let w := fun i => 4 * (emb Φ i a).im
  let j := (lattice Φ).subtype
  let k := Algebra.linearMap ℤ ℝ
  have hk : Function.Injective k := Int.cast_injective
  have hB (x y : lattice Φ) : area w (j x) (j y) ∈ LinearMap.range k := by
    obtain ⟨x, ⟨x₀, rfl⟩⟩ := x
    obtain ⟨y, ⟨y₀, rfl⟩⟩ := y
    exact area_integral Φ a x₀ y₀
  refine ⟨⟨LinearMap.restrictScalarsRange₂ j j k hk (area w) hB, area w,
    fun v u => (LinearMap.restrictScalarsRange₂_apply j j k hk (area w) hB v u).symm,
    ?_, ?_, area_positive w (fun i => mul_pos (by norm_num) (ha i))⟩⟩
  · intro x
    simp [area, mul_comm]
  · intro x y
    simp only [area, LinearMap.mk₂_apply, Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
    apply Finset.sum_congr rfl
    intros
    ring

end Langlands.AbelianScheme.CM
