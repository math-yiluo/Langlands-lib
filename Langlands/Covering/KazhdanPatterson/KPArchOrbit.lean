import Langlands.Covering.KazhdanPatterson.KPArchShear
import Langlands.Covering.KazhdanPatterson.KPArchPlaceSwap
import Langlands.Covering.KazhdanPatterson.KPHeightOrbit
import Langlands.Analysis.NormalizedAverageApproximation

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical Pointwise Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary
variable {K : Type*} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => InfiniteAdelicGL K 2
local notation "A" => ArchimedeanGL K 2
local notation "e" => archimedeanGLCoordinates K 2
local notation "p" => KPArchFactors.p (factors P)
local notation "q" => KPArchFactors.q (factors P)
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜

/-- Upper unipotent at the selected infinite place. -/
def upper (x : 𝕜) : G := (e).symm (P.mixedInclusion 2 (shear x))

/-- Positive diagonal at the chosen height, normalized to determinant norm one. -/
def axis (t : ℝ) : G := p (diagonal P t)

/-- Upper-unipotent left and compact right translation in one factor. -/
def move (z : 𝕜 × U) (g : G) : G := upper P z.1 * g * compact P z.2

theorem continuous_upper : Continuous (upper P) :=
  (e).symm.continuous.comp (P.contMDiff_mixedInclusion.continuous.comp continuous_shear)

theorem continuous_first : Continuous p :=
  (e).symm.continuous.comp (P.contMDiff_mixedInclusion.continuous.comp
    (smooth_project.continuous.comp ((smooth_readPlace P).continuous.comp (e).continuous)))

theorem continuous_other : Continuous q := (continuous_first P).inv.mul continuous_id

theorem continuous_axis : Continuous (axis P) := (continuous_first P).comp (continuous_diagonal P)

theorem continuous_move : Continuous (uncurry (move P)) :=
  (((continuous_upper P).comp continuous_fst.fst).mul continuous_snd).mul
    ((continuous_compact P).comp continuous_fst.snd)

omit [NumberField K] in
@[simp] theorem upper_zero : upper P 0 = 1 := by simp [upper]

omit [NumberField K] in
theorem upper_add (x y : 𝕜) : upper P (x + y) = upper P x * upper P y := by
  simp [upper, shear_add]

omit [NumberField K] in
theorem compact_mul (k l : U) : compact P (k * l) = compact P k * compact P l := by
  simp [compact]

omit [NumberField K] in
@[simp] theorem compact_inv (k : U) : compact P k⁻¹ = (compact P k)⁻¹ := by
  simp [compact]

theorem p_upper (x : 𝕜) : p (upper P x) = upper P x := by simp [factors, first, upper]

theorem p_compact (k : U) : p (compact P k) = compact P k := by simp [factors, first, compact]

theorem p_move (z : 𝕜 × U) (g : G) : p (move P z g) = move P z (p g) := by
  simp only [move, p_mul, p_upper, p_compact]

theorem q_move (z : 𝕜 × U) (g : G) : q (move P z g) = q g := by
  have hu : q (upper P z.1) = 1 := by rw [← p_upper P z.1, q_p]
  have hk : q (compact P z.2) = 1 := by rw [← p_compact P z.2, q_p]
  simp only [move, q_mul, hu, hk, one_mul, mul_one]

omit [NumberField K] in
theorem move_move_inv (z : 𝕜 × U) (g : G) : move P (-z.1, z.2⁻¹) (move P z g) = g := by
  simp only [move, compact_inv, ← mul_assoc, ← upper_add, neg_add_cancel, upper_zero,
    one_mul, mul_inv_cancel_right]

omit [NumberField K] in
theorem H_move (z : 𝕜 × U) (g : G) : H P (move P z g) = H P g := by
  simp [H, move, compact, upper, height_shear]

theorem H_axis (t : ℝ) (g : G) : H P (axis P t * g) = t + H P g := by
  have he (v : G) : H P (p v) = H P v := by simp [H, factors, first]
  rw [← he (axis P t * g), p_mul, axis, p_p, ← p_mul, he, H_diagonal]

@[simp] theorem axis_zero : axis P 0 = 1 := by simp [axis, diagonal, (factors P).p_one]

theorem exists_move (g : G) : ∃ z, p g = move P z (axis P (H P g)) := by
  obtain ⟨x, k, hk⟩ := project_decomposition (readPlace P (e g))
  have hn : (P.place.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr NumberField.InfinitePlace.mult_ne_zero
  refine ⟨(x, k), ?_⟩
  simp only [factors, first, move, axis, upper, compact, diagonal, H,
    ContinuousMulEquiv.apply_symm_apply, readPlace_inclusion, mul_div_cancel_left₀ _ hn,
    hk, map_mul]

/-- The parameter of a shear is recovered from one entry. -/
def upperEntry (g : G) : 𝕜 := (readPlace P (e g)).val 0 1

theorem continuous_upperEntry : Continuous (upperEntry P) :=
  (continuous_apply _).comp ((continuous_apply _).comp ((show Continuous (fun x : (M)ˣ => x.val) from Units.continuous_val).comp
    ((smooth_readPlace P).continuous.comp (e).continuous)))

theorem move_compact {S T : Set G} (hS : IsCompact S) (hT : IsCompact T) :
    ∃ B : Set (𝕜 × U), IsCompact B ∧ ∀ z g, g ∈ S → move P z g ∈ T → z ∈ B := by
  have h := (hT.mul (isCompact_range (continuous_compact P)).inv).mul hS.inv
  refine ⟨_, (h.image (continuous_upperEntry P)).prod isCompact_univ, ?_⟩
  rintro ⟨x,k⟩ g hg ht
  refine ⟨⟨upper P x, ?_, by simp [upperEntry, upper]⟩, mem_univ _⟩
  exact ⟨_, ⟨_, ht, _, inv_mem_inv.mpr (mem_range_self k), rfl⟩, _, inv_mem_inv.mpr hg,
    by simp [move]⟩

private theorem integral_right_image {B C : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] [Group C] [TopologicalSpace C] [CompactSpace C]
    (μ : Measure B) [μ.IsHaarMeasure] (j : C →* B) (hj : Continuous j) (k : C) (φ : B → ℂ) :
    (∫ g, φ (g * j k) ∂μ) = ∫ g, φ g ∂μ := by
  have he := Langlands.Analysis.NormalizedAverage.map_mul_right_eq_self_of_isCompact μ
    j.range (isCompact_range hj) (show j k ∈ j.range from ⟨k, rfl⟩)
  exact ((Homeomorph.mulRight (j k)).measurableEmbedding.integral_map φ).symm.trans
    (congrArg (fun m => ∫ g, φ g ∂m) he)

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2

private local instance : LocallyCompactSpace G := by
  let : LocallyCompactSpace (ArchimedeanMatrix K 2) := inferInstanceAs
    (LocallyCompactSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  let : LocallyCompactSpace A := (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K 2)).locallyCompactSpace
  exact (e).toHomeomorph.isOpenEmbedding.locallyCompactSpace

theorem integral_move (z : 𝕜 × U) (φ : G → ℂ) :
    (∫ g, φ (move P z g) ∂μ) = ∫ g, φ g ∂μ := by
  let j : U →* G := ⟨⟨compact P, by simp [compact]⟩, compact_mul P⟩
  exact (integral_mul_left_eq_self (μ := μ) (fun g => φ (g * j z.2)) (upper P z.1)).trans
    (integral_right_image μ j (continuous_compact P) z.2 φ)

end Langlands.KazhdanPatterson.KPArchRadial
