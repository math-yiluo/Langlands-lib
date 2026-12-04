import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.SignatureProductTraceForm
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Uniqueness and transport of matrix trace-density normalizations -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Set Filter
open scoped BigOperators NNReal Topology Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

section Density

variable {E : Type*} [Field E] [NumberField E] {n : ℕ}

local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "B" => (productMatrixTraceForm (I := E →+* ℝ) (n := n))

variable {H : Type*} [MeasurableSpace H] {μ : Measure H}
  {mat : H → ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)} {V : Submodule ℝ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)} {c : ℝ}

private def traceGram {d : ℕ} (b : Module.Basis (Fin d) ℝ V) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∑ τ : E →+* ℝ,
    (Matrix.trace ((b i : M) τ * (b j : M) τ)).re

private def matrixExpBox {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (ε : ℝ) : Set M :=
  (fun X : V => NormedSpace.exp (X : M)) '' {X | ∀ i, |b.repr X i| < ε}

private theorem traceGram_eq {d : ℕ} (b : Module.Basis (Fin d) ℝ V) :
    traceGram b = LinearMap.BilinForm.toMatrix b ((productMatrixTraceForm (I := E →+* ℝ) (n := n)).restrict V) := by
  ext i j
  simp only [traceGram, Matrix.of_apply, LinearMap.BilinForm.toMatrix_apply,
    LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    productMatrixTraceForm_apply]

/-- The box limit can be used in any finite basis, including a basis whose
index size is given through an equivalence with another Lie algebra. -/
theorem HasTraceDensity.tendsto_basis (hμ : HasTraceDensity μ mat V c)
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) :
    Tendsto (fun ε : ℝ => μ.real (mat ⁻¹' matrixExpBox b ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(traceGram b).det|)) := by
  have hd : d = Module.finrank ℝ V := by
    simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b).symm
  subst d
  exact hμ b

/-- A positive Haar rescaling multiplies the matrix trace-density scale by
the same factor. -/
theorem HasTraceDensity.nnreal_smul (hμ : HasTraceDensity μ mat V c) (a : ℝ≥0) :
    HasTraceDensity (a • μ) mat V ((a : ℝ) * c) := by
  intro b
  change Tendsto (fun ε : ℝ => (a • μ).real (mat ⁻¹' matrixExpBox b ε) /
      (2 * ε) ^ Module.finrank ℝ V) _ _
  have h := (tendsto_const_nhds (x := (a : ℝ))).mul (hμ.tendsto_basis b)
  simp only [measureReal_nnreal_smul_apply, mul_div_assoc, mul_assoc]
  exact h

/-- Two Haar measures at the same positive trace-density scale agree. -/
theorem eq_of_hasTraceDensity [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H]
    {η : Measure H} [IsHaarMeasure μ] [IsHaarMeasure η]
    (hB : ((productMatrixTraceForm (I := E →+* ℝ) (n := n)).restrict V).Nondegenerate) (hc : 0 < c)
    (hμ : HasTraceDensity μ mat V c) (hη : HasTraceDensity η mat V c) : μ = η := by
  let a := haarScalarFactor μ η
  have he : μ = a • η := isMulLeftInvariant_eq_smul μ η
  have hscaled : HasTraceDensity μ mat V ((a : ℝ) * c) := by
    rw [he]
    exact hη.nnreal_smul a
  let b := Module.finBasis ℝ V
  let v := Real.sqrt |(traceGram b).det|
  have hv : 0 < v := Real.sqrt_pos.2 (abs_pos.2 (by
    rw [traceGram_eq]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB))
  have hvalue : (a : ℝ) * c * v = c * v :=
    tendsto_nhds_unique (hscaled.tendsto_basis b) (hμ.tendsto_basis b)
  have ha : a = 1 := by
    apply NNReal.coe_injective
    change (a : ℝ) = 1
    apply mul_right_cancel₀ (mul_pos hc hv).ne'
    rwa [one_mul, ← mul_assoc]
  simpa only [ha, one_smul] using he

variable {H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [BorelSpace H]
  [MeasurableSpace H'] [BorelSpace H']
  {mat' : H' → ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)} {V' : Submodule ℝ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)}
  (φ : H ≃ₜ H') (F : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) ≃ₐ[ℝ] ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)) (hV : V.map F.toLinearMap = V')

private theorem preimage_matrixExpBox {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (ε : ℝ) : F ⁻¹' matrixExpBox (b.map (F.toLinearEquiv.ofSubmodules V V' hV)) ε =
      matrixExpBox b ε := by
  let e := F.toLinearEquiv.ofSubmodules V V' hV
  have hexp (X : V) : F (NormedSpace.exp (X : M)) = NormedSpace.exp ((e X : V') : M) := by
    exact NormedSpace.map_exp F.toRingHom F.toLinearMap.continuous_of_finiteDimensional _
  have hbox (X : V') : (∀ i, |(b.map e).repr X i| < ε) ↔ ∀ i, |b.repr (e.symm X) i| < ε := by
    simp only [Module.Basis.map_repr, LinearEquiv.trans_apply]
  ext x
  change F x ∈ matrixExpBox (b.map e) ε ↔ x ∈ matrixExpBox b ε
  unfold matrixExpBox
  constructor
  · rintro ⟨X, hX, he⟩
    refine ⟨e.symm X, (hbox X).mp hX, F.injective ?_⟩
    rw [hexp, e.apply_symm_apply]
    exact he
  · rintro ⟨X, hX, rfl⟩
    exact ⟨e X, (hbox (e X)).mpr (by simpa only [e.symm_apply_apply, Set.mem_setOf_eq] using hX), (hexp X).symm⟩

include hV in
/-- Matrix algebra equivalences preserving the multiplication trace transport
trace-density normalized Haar measures at the same scale. -/
theorem HasTraceDensity.map_of_algEquiv
    (hmat : ∀ x : H, mat' (φ x) = F (mat x))
    (hB : ∀ X Y : M, B (F X) (F Y) = B X Y)
    (hμ : HasTraceDensity μ mat V c) : HasTraceDensity (μ.map φ) mat' V' c := by
  let e := F.toLinearEquiv.ofSubmodules V V' hV
  intro b'
  let b := b'.map e.symm
  have hb : b.map e = b' := by
    ext i
    simp only [b, Module.Basis.map_apply, e.apply_symm_apply]
  have hGram : traceGram b = traceGram b' := by
    rw [← hb]
    ext i j
    simp only [traceGram_eq, LinearMap.BilinForm.toMatrix_apply, Module.Basis.map_apply,
      LinearMap.BilinForm.restrict_apply]
    exact (hB (b i) (b j)).symm
  have hmass (ε : ℝ) :
      (μ.map φ).real (mat' ⁻¹' matrixExpBox b' ε) = μ.real (mat ⁻¹' matrixExpBox b ε) := by
    simp only [measureReal_def]
    rw [show μ.map φ = μ.map φ.toMeasurableEquiv from rfl, MeasurableEquiv.map_apply]
    congr 1
    have heq : mat' ∘ φ.toMeasurableEquiv = F ∘ mat := funext hmat
    rw [← Set.preimage_comp, heq, Set.preimage_comp, ← hb, preimage_matrixExpBox F hV b]
  have hl := hμ.tendsto_basis b
  rw [hGram] at hl
  change Tendsto (fun ε : ℝ => (μ.map φ).real (mat' ⁻¹' matrixExpBox b' ε) /
    (2 * ε) ^ _) _ _
  simp only [hmass]
  exact hl

end Density

end Langlands.Shimura.KottwitzReal
