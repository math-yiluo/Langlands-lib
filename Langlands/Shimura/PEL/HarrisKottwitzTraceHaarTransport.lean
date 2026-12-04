import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.SignatureProductTraceForm
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Transport of exponential Haar normalization to the matrix charts -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Set Metric Filter
open Langlands.LinearLieGroup Langlands.QuotientIntegration
open scoped BigOperators NNReal Topology Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {E : Type*} [Field E] [NumberField E] {n : ℕ}

local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {J : Subgroup 𝔸ˣ} {𝔧 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra J 𝔧)
  [MeasurableSpace J] [BorelSpace J]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] (φ : H ≃ₜ* J)
  (f : 𝔸 →ₐ[ℝ] ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)) {V : Submodule ℝ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)} (e : 𝔧 ≃ₗ[ℝ] V)

local notation "B" => (productMatrixTraceForm (I := E →+* ℝ) (n := n))
local notation "B𝔧" => LinearMap.compl₁₂ (productMatrixTraceForm (I := E →+* ℝ) (n := n))
  (V.subtype.comp e.toLinearMap) (V.subtype.comp e.toLinearMap)
local notation "mat" => (fun x : J => f (x.val : 𝔸))

theorem regular_of_haar_secondCountable {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [IsHaarMeasure μ] : μ.Regular := by
  let K := Classical.choice (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts L))
  exact regular_of_isMulLeftInvariant K.isCompact K.interior_nonempty K.isCompact.measure_lt_top.ne

private theorem productMatrixTraceForm_adjoint
    (he : ∀ X : 𝔧, f (X : 𝔸) = ((e X : V) : M)) (g : J) (X Y : 𝔧) :
    B𝔧 (h.adjoint g X) (h.adjoint g Y) = B𝔧 X Y := by
  let v : Mˣ := Units.map f.toMonoidHom g.val
  change B (↑(e (h.adjoint g X))) (↑(e (h.adjoint g Y))) = B (↑(e X)) (↑(e Y))
  simp only [← he, h.adjoint_val, map_mul]
  exact productMatrixTraceForm_units_conj v (f X) (f Y)

private theorem preimage_exp_box
    (hf : Function.Injective mat) (he : ∀ X : 𝔧, f (X : 𝔸) = ((e X : V) : M))
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V) {ε : ℝ} (hε : 0 < ε) :
    φ.symm ⁻¹' ((mat ∘ φ) ⁻¹' ((fun X : V => NormedSpace.exp (X : M)) ''
      {X | ∀ i, |b.repr X i| < ε})) = h.exponentialBox (b.map e.symm) ε := by
  have hexp (X : 𝔧) : mat (h.expG X) = NormedSpace.exp ((e X : V) : M) := by
    change f (NormedSpace.exp (X : 𝔸)) = _
    rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f
      f.toLinearMap.continuous_of_finiteDimensional _
      ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _), he]
    exact rfl
  ext g
  change mat (φ (φ.symm g)) ∈ (fun X : V => NormedSpace.exp (X : M)) ''
      {X | ∀ i, |b.repr X i| < ε} ↔ _
  rw [φ.apply_symm_apply]
  constructor
  · rintro ⟨X, hX, hXg⟩
    refine ⟨b.equivFun X, ?_, ?_⟩
    · rw [mem_ball, dist_pi_lt_iff hε]
      simpa only [Real.dist_eq, Pi.zero_apply, sub_zero, Module.Basis.equivFun_apply,
        Set.mem_setOf_eq] using hX
    · change h.expG ((b.map e.symm).equivFun.symm (b.equivFun X)) = g
      rw [Module.Basis.map_equivFun, LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_symm]
      apply hf
      rw [hexp, e.apply_symm_apply]
      exact hXg
  · rintro ⟨x, hx, rfl⟩
    refine ⟨b.equivFun.symm x, ?_, ?_⟩
    · rw [mem_ball, dist_pi_lt_iff hε] at hx
      have heq : ∀ i, b.repr (b.equivFun.symm x) i = x i := fun i =>
        congrFun (b.equivFun.apply_symm_apply x) i
      simpa only [Set.mem_setOf_eq, heq, Real.dist_eq, Pi.zero_apply, sub_zero] using hx
    · change _ = mat (h.expG ((b.map e.symm).equivFun.symm x))
      rw [hexp, Module.Basis.map_equivFun, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
        e.apply_symm_apply]

include h in
/-- An exponential matrix model gives a two-sided Haar measure with the
matrix trace normalization on the actual group. -/
theorem exists_normalized_traceHaar
    (hf : Function.Injective mat) (he : ∀ X : 𝔧, f (X : 𝔸) = ((e X : V) : M))
    (hB : ((productMatrixTraceForm (I := E →+* ℝ) (n := n)).restrict V).Nondegenerate) :
    ∃ μ : Measure H, IsHaarMeasure μ ∧ IsMulRightInvariant μ ∧
      HasTraceDensity μ (mat ∘ φ) V 1 := by
  have hBJ : LinearMap.BilinForm.Nondegenerate B𝔧 := hB.congr e.symm
  obtain ⟨η, hη, hr, hdensity⟩ :=
    h.exists_normalizedInvariantHaar B𝔧 hBJ (productMatrixTraceForm_adjoint h f e he)
  letI : IsHaarMeasure η := hη
  letI : IsMulRightInvariant η := hr
  refine ⟨η.map φ.symm, inferInstance, isMulRightInvariant_map φ.symm η, ?_⟩
  intro b
  have hgram : LinearMap.BilinForm.toMatrix (b.map e.symm) B𝔧 =
      Matrix.of (fun i j => ∑ τ : E →+* ℝ,
        (Matrix.trace ((b i : M) τ * (b j : M) τ)).re) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply]
    change B (↑(e (e.symm (b i)))) (↑(e (e.symm (b j)))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply, productMatrixTraceForm_apply]
  have hl := hdensity.tendsto_basis h (b.map e.symm)
  rw [hgram] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpre := preimage_exp_box h φ f e hf he b hε
  have hm : (η.map φ.symm) ((mat ∘ φ) ⁻¹' ((fun X : V => NormedSpace.exp (X : M)) ''
      {X | ∀ i, |b.repr X i| < ε})) = η (h.exponentialBox (b.map e.symm) ε) := by
    rw [← hpre]
    exact φ.symm.toHomeomorph.toMeasurableEquiv.map_apply _
  simp only [measureReal_def, hm]

omit [MeasurableSpace J] [BorelSpace J] in
include h in
/-- The same normalized Haar measure, with the Borel structure on the
matrix group chosen internally. -/
theorem exists_normalized_traceHaar_borel
    (hf : Function.Injective mat) (he : ∀ X : 𝔧, f (X : 𝔸) = ((e X : V) : M))
    (hB : ((productMatrixTraceForm (I := E →+* ℝ) (n := n)).restrict V).Nondegenerate) :
    ∃ μ : Measure H, IsHaarMeasure μ ∧ IsMulRightInvariant μ ∧
      HasTraceDensity μ (mat ∘ φ) V 1 := by
  letI : MeasurableSpace J := borel J
  haveI : BorelSpace J := ⟨rfl⟩
  exact exists_normalized_traceHaar h φ f e hf he hB

end Langlands.Shimura.KottwitzReal
