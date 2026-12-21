import Langlands.Covering.KazhdanPatterson.KPTraceSpinSigns
import Langlands.Covering.KazhdanPatterson.KPTraceCompactSmoothing

/-! # Compact symmetry of real spin radial convolution powers -/

noncomputable section
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.RealSpinCover
open Langlands.Hecke Langlands.Analysis Langlands.Archimedean
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped CompactlySupported

variable {m : ℕ} {G : Type} [Group G] [TopologicalSpace G] (C : RealSpinCover m G)
local notation "Spin" => (RealCliffordSpin m)
local notation "b" => (realSpinBasis m)
local notation "D" => (C.signs)
local notation "K" => (C.orthogonal)
local notation "P" => (C.positive)

/-- Spin radiality with support in the positive determinant subgroup. -/
structure IsPositiveSpinRadial (F : G → ℂ) : Prop where
  radial : C.IsSpinRadial C.j F
  vanish : ∀ g ∉ C.positive, F g = 0

variable [IsTopologicalGroup G]

theorem isPositiveSpinRadial_test [T2Space G] (F : C_c(Langlands.GeneralLinear m ℝ, ℂ))
    (hl : ∀ k : unitaryCompact ℝ m, ∀ g, F (k.val * g) = F g)
    (hr : ∀ k : unitaryCompact ℝ m, ∀ g, F (g * k.val) = F g) :
    C.IsPositiveSpinRadial (C.test F) :=
  ⟨C.isSpinRadial_test F hl hr, C.test_of_notMem F⟩

section Powers
variable {C} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [μ.IsMulRightInvariant]

theorem IsPositiveSpinRadial.convolution {F J : C_c(G, ℂ)} (hf : C.IsPositiveSpinRadial F)
    (hj : C.IsPositiveSpinRadial J) : C.IsPositiveSpinRadial (convolutionIntegral μ F J) := by
  refine ⟨hf.radial.convolution μ hj.radial, ?_⟩
  intro g hg
  have he (y : G) : F y * J (y⁻¹*g) = 0 := by
    by_cases hy : y ∈ P
    · have h : y⁻¹*g ∉ P := mt ((P).mul_mem_cancel_left ((P).inv_mem hy)).mp hg
      rw [hj.vanish _ h, mul_zero]
    · rw [hf.vanish _ hy, zero_mul]
  simp only [convolutionIntegral, he, integral_zero]

theorem IsPositiveSpinRadial.powers [LocallyCompactSpace G] [SecondCountableTopology G]
    {F : C_c(G, ℂ)} (hf : C.IsPositiveSpinRadial F) (n : ℕ) :
    C.IsPositiveSpinRadial (compactlySupportedMulConvolutionPowers μ F n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact hf.convolution μ ih

end Powers

variable [NeZero m]

private theorem inverse_factor {k : G} (hk : k ∈ K) :
    ∃ (s : Spin) (d : D), k⁻¹ = C.j s * d.val⁻¹ ∧ (k ∈ P → d = 1) := by
  by_cases h : k ∈ P
  · exact ⟨C.spin k⁻¹, 1, by simp [C.orthogonal_positive ((K).inv_mem hk) ((P).inv_mem h)],
      fun _ => rfl⟩
  obtain ⟨d,hd⟩ := C.surjective (realReflectionGL (0 : Fin m))
  obtain ⟨s,hs⟩ := C.orthogonal_negative ((K).inv_mem hk) (mt (P).inv_mem_iff.mp h) hd
  exact ⟨s, ⟨d⁻¹, (D).inv_mem (C.reflection_mem_signs hd)⟩, by simpa only [inv_inv] using hs,
    fun h' => (h h').elim⟩

variable [Fintype C.signs]

theorem radial_expansion {F : G → ℂ} (hf : C.IsSpinRadial C.j F) (k : G) (hk : k ∈ K) :
    ∃ t : D → ℂ, (∀ x, F (k⁻¹ * x) = ∑ d : D, t d * F (d.val⁻¹ * x)) ∧
      (k ∈ P → ∀ d : D, t d ≠ 0 → ∃ e : D, d⁻¹ = e * d * e⁻¹) := by
  classical
  obtain ⟨s,d,hs,hd⟩ := C.inverse_factor hk
  let r := fun S : RealSpinIndex m => d * (⟨C.j (b S), C.basis_mem_signs S⟩ : D)
  let c := fun S : RealSpinIndex m => (realSpinTrace m (s * b S) : ℂ)
  refine ⟨fun a => ∑ S, if r S = a then c S else 0, ?_, ?_⟩
  · intro x
    rw [hs, mul_assoc]
    refine (hf.spin (d.val⁻¹ * x) s).trans ?_
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, r, c, Subgroup.coe_mul,
      _root_.mul_inv_rev, map_inv, mul_assoc, Complex.real_smul]
  · intro hp a ha
    obtain ⟨S,_,hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have he : r S = a := by by_contra h; simp [h] at hS
    subst a
    obtain ⟨e,he,h⟩ := C.basis_inv_conjugate S
    refine ⟨⟨e,he⟩, Subtype.ext ?_⟩
    simpa only [r, hd hp, one_mul, Subgroup.coe_inv, Subgroup.coe_mul] using h

variable {C}

theorem IsPositiveSpinRadial.compactSymmetry {F : G → ℂ} (hf : C.IsPositiveSpinRadial F) :
    KPTraceCompactSymmetry F (C.transposeHomeomorph C.covering) K D P C.diagonalSet where
  reverse := C.transposeLift_mul C.covering
  involutive := C.transposeLift_involutive C.covering
  fixed := C.radial_transpose hf.radial hf.vanish
  support g h := by by_contra hg; exact h (hf.vanish g hg)
  factor := C.cartan
  le := C.signs_le
  diagonal _ ha d := C.signs_commute d.property ha
  pos := C.diag_mem_positive
  symm := by rintro _ ⟨t,rfl⟩; exact C.transposeLift_diagonal C.covering t
  inv _ hk := C.transposeLift_of_mem C.covering hk
  central _ hk := C.radial_orthogonal hf.radial hk
  expansion := C.radial_expansion hf.radial

end Langlands.KazhdanPatterson.RealSpinCover
