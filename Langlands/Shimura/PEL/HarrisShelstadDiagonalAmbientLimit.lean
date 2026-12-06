import Langlands.Shimura.PEL.HarrisKottwitzOrbitalIntegrability
import Langlands.Shimura.PEL.HarrisShelstadRegularCompactness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuity of the Harris diagonal ambient integral at separated spectra -/

noncomputable section

open Algebra Filter Matrix MeasureTheory MeasureTheory.Measure NumberField Topology
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "P" => pointMatrices D C

/-- At fixed multiplier, the conjugation pullbacks along a convergent sequence of
diagonal points with injective spectra, including its limit, have a common compact
support. Their ambient Haar integrals converge to that of the limit pullback. -/
def HarrisDiagonalAmbientLimitStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (f : TestFunction σ χ) (γ₀ : G) (γ : ℕ → G) (d₀ : I → Fin n → ℂ)
    (d : ℕ → I → Fin n → ℂ),
    (∀ τ, P γ₀ τ = diagonal (d₀ τ)) →
    (∀ k τ, P (γ k) τ = diagonal (d k τ)) →
    (∀ τ, Function.Injective (d₀ τ)) →
    (∀ k τ, Function.Injective (d k τ)) →
    (∀ k, multiplier σ (γ k) = multiplier σ γ₀) →
    Tendsto γ atTop (𝓝 γ₀) →
    ∃ K : Set G₁, IsCompact K ∧
      tsupport (fun g : G₁ => f.toFun (g.val⁻¹ * γ₀ * g.val)) ⊆ K ∧
      (∀ k, tsupport (fun g : G₁ => f.toFun (g.val⁻¹ * γ k * g.val)) ⊆ K) ∧
      Tendsto (fun k => ∫ g : G₁, f.toFun (g.val⁻¹ * γ k * g.val) ∂μ) atTop
        (𝓝 (∫ g : G₁, f.toFun (g.val⁻¹ * γ₀ * g.val) ∂μ))

theorem harrisDiagonalAmbientLimit : HarrisDiagonalAmbientLimitStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ f γ₀ γ d₀ d hdiag₀ hdiag hinj₀ hinj hmult hγ
  let : IsHaarMeasure μ := hμ
  let : T2Space G₁ := t2Space_normOne σ
  have hf : Continuous f.toFun := continuous_of_isSmoothReal σ f.smooth
  let entries (x : G) (τ : I) (i : Fin n) := P x τ i i
  have hentries : Continuous entries :=
    continuous_pi fun τ => continuous_pi fun i =>
      ((continuous_apply τ).comp (continuous_pointMatrices D C)).matrix_elem i i
  have hentries₀ : entries γ₀ = d₀ := by
    funext τ i
    simp [entries, hdiag₀]
  have hentriesk (k : ℕ) : entries (γ k) = d k := by
    funext τ i
    simp [entries, hdiag]
  have hd : Tendsto d atTop (𝓝 d₀) := by
    simpa only [Function.comp_def, hentries₀, hentriesk] using
      (hentries.continuousAt (x := γ₀)).tendsto.comp hγ
  let T := insert d₀ (Set.range d)
  have hT : IsCompact T := hd.isCompact_insert_range
  have hTinj : ∀ a ∈ T, ∀ τ, Function.Injective (a τ) := by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨k, rfl⟩
    · exact hinj₀
    · exact hinj k
  let liftSlice (x : G₁) : G := scalarPoint σ (scale σ γ₀) * x.val
  let L := liftSlice '' tsupport (fun x : G₁ => f.toFun x.val)
  have hL : IsCompact L := f.compact.isCompact.image
    (continuous_const.mul continuous_subtype_val)
  have hLmem {x : G} (hx : multiplier σ x = multiplier σ γ₀) (hfx : f.toFun x ≠ 0) :
      x ∈ L := by
    have hs : scale σ x = scale σ γ₀ := by simp only [scale, hx]
    have he : liftSlice (normalized σ x) = x := by
      dsimp [liftSlice]
      rw [← hs, scalarPoint_mul_normalized]
    refine ⟨normalized σ x, subset_tsupport _ ?_, he⟩
    intro hz
    apply hfx
    rw [← he]
    change (orbitalTest D γ₀ f.toFun) (normalized σ x) = 0
    rw [orbitalTest_eq_scale_smul D f γ₀]
    simp only [Pi.smul_apply, hz, smul_zero]
  obtain ⟨K, hK, hconj⟩ :=
    harrisSeparatedDiagonalConjugatorCompactness D C T hT hTinj L hL
  let pullback (x : G) (g : G₁) := f.toFun (g.val⁻¹ * x * g.val)
  have hpullback {a : I → Fin n → ℂ} (ha : a ∈ T) {x : G}
      (hdiagx : ∀ τ, P x τ = diagonal (a τ)) (hx : multiplier σ x = multiplier σ γ₀)
      {g : G₁} (hg : pullback x g ≠ 0) :
      g.val⁻¹ * x * g.val ∈ L ∧ g ∈ K := by
    have hν : multiplier σ (g.val⁻¹ * x * g.val) = multiplier σ γ₀ := by
      rw [_root_.map_mul, _root_.map_mul, map_inv, hx, mul_comm ((multiplier σ) g.val)⁻¹,
        mul_assoc, inv_mul_cancel, mul_one]
    have hy := hLmem hν hg
    exact ⟨hy, hconj a ha x hdiagx g hy⟩
  have hsupp {a : I → Fin n → ℂ} (ha : a ∈ T) {x : G}
      (hdiagx : ∀ τ, P x τ = diagonal (a τ)) (hx : multiplier σ x = multiplier σ γ₀) :
      tsupport (pullback x) ⊆ K :=
    closure_minimal (fun _ hg => (hpullback ha hdiagx hx hg).2) hK.isClosed
  have hd₀ : d₀ ∈ T := Set.mem_insert _ _
  have hdk (k : ℕ) : d k ∈ T := Set.mem_insert_of_mem _ (Set.mem_range_self k)
  refine ⟨K, hK, hsupp hd₀ hdiag₀ rfl, fun k => hsupp (hdk k) (hdiag k) (hmult k), ?_⟩
  obtain ⟨B, hB⟩ := hL.bddAbove_image hf.norm.continuousOn
  let bound := K.indicator (fun (_ : G₁) => max B 0)
  have hbound : Integrable bound μ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  change Tendsto (fun k => ∫ g, pullback (γ k) g ∂μ) atTop
    (𝓝 (∫ g, pullback γ₀ g ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact Eventually.of_forall fun k =>
      (hf.comp (((continuous_inv.comp continuous_subtype_val).mul continuous_const).mul
        continuous_subtype_val)).aestronglyMeasurable
  · refine Eventually.of_forall fun k => ae_of_all _ fun g => ?_
    by_cases hz : pullback (γ k) g = 0
    · rw [hz, _root_.norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_right B 0) _
    · obtain ⟨hy, hg⟩ := hpullback (hdk k) (hdiag k) (hmult k) hz
      change ‖f.toFun (g.val⁻¹ * γ k * g.val)‖ ≤ K.indicator (fun _ => max B 0) g
      rw [Set.indicator_of_mem hg]
      exact (hB ⟨_, hy, rfl⟩).trans (le_max_left _ _)
  · exact hbound
  · refine ae_of_all _ fun g => ?_
    have hc : Continuous (fun x : G => pullback x g) :=
      hf.comp ((continuous_const.mul continuous_id).mul continuous_const)
    exact hc.continuousAt.tendsto.comp hγ

end Langlands.Shimura.KottwitzReal
