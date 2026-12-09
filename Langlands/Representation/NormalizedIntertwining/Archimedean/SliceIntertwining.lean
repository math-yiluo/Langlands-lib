import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointCharacters
import Langlands.Representation.NormalizedIntertwining.Archimedean.RadicalExchangeProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExchangeIdentity

/-!
# The slices of the intertwining integrals

The slices of the intertwining integrals of `σ` and of `σ⁻¹` as integrals over the inversion
radical of the slices of the integrated function. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean Langlands.HarmonicAnalysis
open scoped ENNReal NNReal Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F]

local instance glBorelSI {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpaceSI {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩

/-- A Bochner integral identity from the corresponding identity of lower integrals of all
measurable functions. -/
theorem integral_comp_eq_of_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ξ : Measure α} {p q : α → β} (hp : Measurable p) (hq : Measurable q) (c : ℝ≥0)
    (h : ∀ f : β → ℝ≥0∞, Measurable f → ∫⁻ x, f (p x) ∂ξ = c * ∫⁻ x, f (q x) ∂ξ)
    {Φ : β → ℂ} (hΦ : StronglyMeasurable Φ) :
    ∫ x, Φ (p x) ∂ξ = ((c : ℝ) : ℂ) * ∫ x, Φ (q x) ∂ξ := by
  have hmap : ξ.map p = (c : ℝ≥0∞) • ξ.map q := by
    ext S hS
    rw [Measure.map_apply hp hS, Measure.smul_apply, Measure.map_apply hq hS, smul_eq_mul]
    have h1 := h (S.indicator 1) (measurable_one.indicator hS)
    have ep : (fun x => S.indicator (1 : β → ℝ≥0∞) (p x)) = (p ⁻¹' S).indicator 1 := by
      funext x
      exact (Set.indicator_comp_right p).symm
    have eq : (fun x => S.indicator (1 : β → ℝ≥0∞) (q x)) = (q ⁻¹' S).indicator 1 := by
      funext x
      exact (Set.indicator_comp_right q).symm
    rw [ep, eq, lintegral_indicator_one (hp hS), lintegral_indicator_one (hq hS)] at h1
    exact h1
  rw [← integral_map hp.aemeasurable hΦ.aestronglyMeasurable, hmap, integral_smul_measure,
    integral_map hq.aemeasurable hΦ.aestronglyMeasurable, ENNReal.coe_toReal, Complex.real_smul]

variable [MeasurableSpace F] [BorelSpace F]

/-- **Moving a Levi element across the inversion radical.** For `m` in the block Levi of `A` and
`m' = τ m` the corresponding element of the Levi of `τA`, the integral of
`φ(w⁻¹ n(x) ι'(m') h)` over the coordinates of `N_τ` is `forwardScale m` times that of
`φ(ι(m) w⁻¹ n(x) h)`. -/
theorem integral_inversionRadical_levi {n : ℕ} (A : BlockShape n) (τ : Equiv.Perm (Fin A.length))
    (μ : Measure F) [μ.IsAddHaarMeasure] (m : A.Levi F) {φ : Langlands.GeneralLinear n F → ℂ}
    (hφ : Continuous φ) (h : Langlands.GeneralLinear n F) :
    ∫ x, φ ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x *
        (permutedShape A τ).leviEmbedding F (permutedLevi A τ m) * h)
        ∂(Measure.pi fun _ => μ) =
      ((forwardScale A τ m : ℝ) : ℂ) * ∫ x, φ (A.leviEmbedding F m *
        ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x * h))
        ∂(Measure.pi fun _ => μ) := by
  have hconj : (permutedShape A τ).leviEmbedding F (permutedLevi A τ m) =
      weylRepresentative F A τ * A.leviEmbedding F m * (weylRepresentative F A τ)⁻¹ :=
    (weylRepresentative_conj_permutedLevi A τ m).symm
  have hfwd : Continuous (forwardRadicalPoint (F := F) A τ) := by
    have h0 : (forwardRadicalPoint (F := F) A τ) =
        fun x => (weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x *
          weylRepresentative F A τ :=
      funext fun x => forwardRadicalPoint_eq_inversionRadical A τ x
    rw [h0]
    exact (continuous_const.mul (continuous_inversionRadical A τ)).mul continuous_const
  have e1 : (fun x => φ ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x *
      (permutedShape A τ).leviEmbedding F (permutedLevi A τ m) * h)) =
      fun x => φ (forwardRadicalPoint A τ x * A.leviEmbedding F m *
        ((weylRepresentative F A τ)⁻¹ * h)) := by
    funext x
    rw [hconj, forwardRadicalPoint_eq_inversionRadical]
    congr 1
    group
  have e2 : (fun x => φ (A.leviEmbedding F m *
      ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x * h))) =
      fun x => φ (A.leviEmbedding F m * forwardRadicalPoint A τ x *
        ((weylRepresentative F A τ)⁻¹ * h)) := by
    funext x
    rw [forwardRadicalPoint_eq_inversionRadical]
    congr 1
    group
  rw [e1, e2]
  refine integral_comp_eq_of_lintegral
    (p := fun x => forwardRadicalPoint A τ x * A.leviEmbedding F m *
      ((weylRepresentative F A τ)⁻¹ * h))
    (q := fun x => A.leviEmbedding F m * forwardRadicalPoint A τ x *
      ((weylRepresentative F A τ)⁻¹ * h))
    ((hfwd.mul continuous_const).mul continuous_const).measurable
    ((continuous_const.mul hfwd).mul continuous_const).measurable _ (fun f hf => ?_)
    hφ.measurable.stronglyMeasurable
  have hmeas : Measurable fun z : Langlands.GeneralLinear n F =>
      f (A.leviEmbedding F m * z * ((weylRepresentative F A τ)⁻¹ * h)) :=
    hf.comp ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have key := lintegral_forward_conj A τ μ m
    (fun z => f (A.leviEmbedding F m * z * ((weylRepresentative F A τ)⁻¹ * h))) hmeas
  have e : ∀ y, A.leviEmbedding F m * ((A.leviEmbedding F m)⁻¹ * forwardRadicalPoint A τ y *
      A.leviEmbedding F m) * ((weylRepresentative F A τ)⁻¹ * h) =
      forwardRadicalPoint A τ y * A.leviEmbedding F m * ((weylRepresentative F A τ)⁻¹ * h) :=
    fun y => by group
  simp only [e] at key
  exact key

omit [MeasurableSpace F] [BorelSpace F] in
theorem forwardScale_pos {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (m : B.Levi F) : 0 < (forwardScale B σ m : ℝ) := by
  rw [coe_forwardScale]
  exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (blockNorm_pos B m i) _

theorem scalar_cancel {a : ℂ} (ha : a ≠ 0) (b I : ℂ) : (a * b)⁻¹ * (a * I) = b⁻¹ * I := by
  rw [mul_inv, mul_comm a⁻¹, mul_assoc, ← mul_assoc a⁻¹, inv_mul_cancel₀ ha, one_mul]

variable {N : ℕ} {B : BlockShape N} (σ : Equiv.Perm (Fin B.length)) {π : Blocks F B}

/-- **The slices of the intertwining integral of `σ`.** For `f ∈ I(π, s)` and the intertwining
integral `A` of `σ`, the slice of `A f` at `h`, read at `σ m`, is the integral over the
coordinates of `N_σ` of the slices of `f` at `w⁻¹ n(x) h`, read at `m`. -/
theorem slice_intertwining_forward {s : Fin B.length → ℂ} (μF : AdditiveHaarMeasure F)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μF σ π s A) (f : inducedKFinite π s)
    (h : Langlands.GeneralLinear N F) (m : B.Levi F) :
    slice (permutedShape B σ) (permutedParameter σ s)
        (((A : inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks σ π)
          (permutedParameter σ s)) f : Langlands.GeneralLinear N F → ℂ)) h
        (permutedLevi B σ m) =
      ∫ x, slice B s (f : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h) m
        ∂(Measure.pi fun _ => μF.measure) := by
  have hfs : ((forwardScale B σ m : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (forwardScale_pos B σ m).ne'
  simp only [slice]
  rw [← (hA f _).2, integral_const_mul]
  have e : (fun x => (f : Langlands.GeneralLinear N F → ℂ) ((weylRepresentative F B σ)⁻¹ *
      inversionRadical F B σ x * ((permutedShape B σ).leviEmbedding F (permutedLevi B σ m) * h))) =
      fun x => (f : Langlands.GeneralLinear N F → ℂ) ((weylRepresentative F B σ)⁻¹ *
      inversionRadical F B σ x * (permutedShape B σ).leviEmbedding F (permutedLevi B σ m) * h) := by
    funext x
    simp only [mul_assoc]
  rw [e, integral_inversionRadical_levi B σ μF.measure m f.2.1.1.continuous h,
    inducingCharacter_permutedLevi_eq]
  exact scalar_cancel hfs _ _

/-- **The slices of the intertwining integral of `σ⁻¹`.** For `g ∈ I(σπ, σ s₀)` and the
intertwining integral `A'` of `σ⁻¹` for the shape `σB`, the slice of `A' g` for the shape `B` at
`h`, read at `m`, is the integral over the coordinates of `N_{σ⁻¹}` of the slices of `g` at
`w'⁻¹ n'(y) h`, read at `σ m`. -/
theorem slice_intertwining_reverse {s₀ : Fin B.length → ℂ} (μF : AdditiveHaarMeasure F)
    {A' : InducedMap (B := permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s₀)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s₀))}
    (hA' : IsIntertwiningIntegral (B := permutedShape B σ) μF σ⁻¹ (permutedBlocks σ π)
      (permutedParameter σ s₀) A')
    (g : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s₀))
    (h : Langlands.GeneralLinear N F) (m : B.Levi F) :
    slice B s₀ (((A' : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s₀) →ₗ[ℂ]
          inducedKFinite (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
            (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s₀))) g :
          Langlands.GeneralLinear N F → ℂ)) h m =
      ∫ y, slice (permutedShape B σ) (permutedParameter σ s₀)
        (g : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F (permutedShape B σ) σ⁻¹)⁻¹ *
          inversionRadical F (permutedShape B σ) σ⁻¹ y * h) (permutedLevi B σ m)
        ∂(Measure.pi fun _ => μF.measure) := by
  have hfs : ((forwardScale (permutedShape B σ) σ⁻¹ (permutedLevi B σ m) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (forwardScale_pos _ _ _).ne'
  have hL : (permutedShape (permutedShape B σ) σ⁻¹).leviEmbedding F
      (permutedLevi (permutedShape B σ) σ⁻¹ (permutedLevi B σ m)) = B.leviEmbedding F m :=
    leviEmbedding_eq_of_shape_eq (permutedShape_reverse B σ) (reverseLevi B σ)
      (reverseLevi_heq B σ) m
  simp only [slice]
  rw [← (hA' g _).2, integral_const_mul]
  have e : (fun y => (g : Langlands.GeneralLinear N F → ℂ)
      ((weylRepresentative F (permutedShape B σ) σ⁻¹)⁻¹ *
        inversionRadical F (permutedShape B σ) σ⁻¹ y * (B.leviEmbedding F m * h))) =
      fun y => (g : Langlands.GeneralLinear N F → ℂ)
      ((weylRepresentative F (permutedShape B σ) σ⁻¹)⁻¹ *
        inversionRadical F (permutedShape B σ) σ⁻¹ y *
        (permutedShape (permutedShape B σ) σ⁻¹).leviEmbedding F
          (permutedLevi (permutedShape B σ) σ⁻¹ (permutedLevi B σ m)) * h) := by
    funext y
    rw [hL]
    simp only [mul_assoc]
  rw [e, integral_inversionRadical_levi (permutedShape B σ) σ⁻¹ μF.measure (permutedLevi B σ m)
    g.2.1.1.continuous h, ← forwardScale_reverse_mul B σ s₀ m]
  exact scalar_cancel hfs _ _

end Langlands.NormalizedIntertwining.Archimedean
