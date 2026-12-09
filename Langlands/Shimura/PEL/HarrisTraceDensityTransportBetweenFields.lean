import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.PEL.HarrisKottwitzTraceDensityTransport

/-! # Transport of matrix trace densities between number fields -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Set Filter
open scoped BigOperators NNReal Topology Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

open private traceGram matrixExpBox traceGram_eq from Langlands.Shimura.PEL.HarrisKottwitzTraceDensityTransport

section Density

variable {E : Type*} [Field E] [NumberField E] {n : ℕ}

local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "B" => (productMatrixTraceForm (I := E →+* ℝ) (n := n))

variable {H : Type*} [MeasurableSpace H] {μ : Measure H}
  {mat : H → ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)} {V : Submodule ℝ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)} {c : ℝ}

variable {E' : Type*} [Field E'] [NumberField E']

local notation "M'" => ((E' →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "B'" => (productMatrixTraceForm (I := E' →+* ℝ) (n := n))

variable {H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [BorelSpace H]
  [MeasurableSpace H'] [BorelSpace H']
  {mat' : H' → ((E' →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)}
  {V' : Submodule ℝ ((E' →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)}
  (φ : H ≃ₜ H')
  (F : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) ≃ₐ[ℝ] ((E' →+* ℝ) → Matrix (Fin n) (Fin n) ℂ))
  (hV : V.map F.toLinearMap = V')

private theorem preimage_matrixExpBox {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (ε : ℝ) : F ⁻¹' matrixExpBox (b.map (F.toLinearEquiv.ofSubmodules V V' hV)) ε =
      matrixExpBox b ε := by
  let e := F.toLinearEquiv.ofSubmodules V V' hV
  have hexp (X : V) : F (NormedSpace.exp (X : M)) = NormedSpace.exp ((e X : V') : M') := by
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
    exact ⟨e X,
      (hbox (e X)).mpr (by simpa only [e.symm_apply_apply, Set.mem_ofPred_eq] using hX),
      (hexp X).symm⟩

include hV in
/-- Matrix algebra equivalences preserving the multiplication trace transport
trace-density normalized Haar measures at the same scale. -/
theorem HasTraceDensity.map_of_algEquiv_betweenFields
    (hmat : ∀ x : H, mat' (φ x) = F (mat x))
    (hB : ∀ X Y : M, B' (F X) (F Y) = B X Y)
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
