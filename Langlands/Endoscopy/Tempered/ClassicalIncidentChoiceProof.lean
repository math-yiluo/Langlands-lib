import Langlands.Endoscopy.Tempered.ClassicalIncidentChoiceStatement
import Langlands.Endoscopy.Tempered.ClassicalSeparableSlicesProof
import Langlands.Endoscopy.Tempered.IncidentChoiceProof

/-! # Reading regular coefficients from one semisimple orbit -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Generic MeasureTheory NormedSpace
open scoped Matrix.Norms.Elementwise

universe i o k
namespace ClassicalIncidentChoice

set_option maxHeartbeats 3600000 in
private theorem matrix {F E ι J : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CompleteSpace F] [NontriviallyNormedField E]
    [NormedAlgebra F E] [FiniteDimensional F E] [Fintype ι] [DecidableEq ι] [Fintype J]
    (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E)) [MulAction G Y]
    [ContinuousSMul G Y] [SMulCommClass G F Y]
    (P : Y → Prop) (β₀ : LinearMap.BilinForm F Y) (χ : Y → J → F) (dim : ℕ)
    (h : MatrixSeparableData.{i,o,k} G Y P β₀ χ dim)
    (hscale : ∀ [MeasurableSpace G] [BorelSpace G], ∀ y, P y → ∀ s : Fˣ,
      ∃ g : G, g • y = s ^ 2 • y) : MatrixIncidentData.{i,o,k} G Y P β₀ χ dim := by
  obtain ⟨hχ, hinv, d, C, hd, hC, hrow⟩ := h
  refine ⟨hχ, hinv, d, C, hd, hC, ?_⟩
  intro mG bG μ _ mY bY e ψ c A β X he he0 hexp hp
  obtain ⟨hdet, a, ha, hslices⟩ := hrow e ψ c A he he0 hexp hp
  refine ⟨hdet, a, ha, ?_⟩
  intro mb bb db _ dy s I O D N b x u incident hdy hreg hD hN hA hs hdim hcount hX hcov hm
  have hfix (r) : ∃ g : G, (s ^ 2) • (g • x r) = x r := by
    obtain ⟨g, hg⟩ := hscale (x r) (hreg r) s⁻¹
    exact ⟨g, by rw [hg, inv_pow, smul_inv_smul]⟩
  have hcriterion (w : Fin A.count → ℂ) (Δ : O → ℂ)
      (hw : ∀ r j, incident r j → w j = Δ r * u j) : (A.withWeights w).RegularSlices D s Δ := by
    refine hslices db dy s D N w Δ b hdy hreg hD hN hA hs hdim hcount hX hcov hm ?_
    intro r j hij
    exact (hw r j hij).trans (mul_assoc _ _ _).symm
  obtain ⟨R, hR, hne, hall, hone⟩ := incidentChoice A D N s u hD hfix hcriterion
  refine ⟨R, hR, hne, hall, hone, ?_⟩
  intro t
  exact hcriterion (fun j => u j * t j) (fun r => t (R r)) (fun r j hj => by
    exact (mul_comm _ _).trans (congrArg (fun v => t v * u j) ((hR r j).mp hj)))

end ClassicalIncidentChoice

set_option maxHeartbeats 1700000 in
theorem classicalIncidentChoice : ClassicalIncidentChoiceStatement.{i,o,k} := by
  constructor
  · intro F _ _ _ _ _ _ m d
    let _ := evenAdjoint m d
    obtain ⟨hlc, hsc, _, hcont, hcomm, _⟩ := evenAction F m d
    refine ClassicalIncidentChoice.matrix _ _ _ _ _ _ (classicalSeparableSlices.{i,o,k}.1 F m d) ?_
    intro _ _ x hx s
    obtain ⟨g, _, hg, _⟩ := (evenOrbit F m d x).2 hx.1 s
    exact ⟨g, hg⟩
  · intro F _ _ _ _ _ a _ n
    let := LocalGalois.localNormedField F
    let := LocalGalois.localNormedField_complete F
    let := LocalField.FiniteExtension.normedField F (TraceCartan.Extension a)
    let := LocalField.FiniteExtension.normedAlgebra F (TraceCartan.Extension a)
    let := unitaryAdjoint a (n+1)
    obtain ⟨hlc, hsc, _, hcont, hcomm, _⟩ := unitaryAction F a (n+1)
    refine ClassicalIncidentChoice.matrix _ _ _ _ _ _ (classicalSeparableSlices.{i,o,k}.2 F a n) ?_
    intro _ _ x hx s
    obtain ⟨g, _, hg, _⟩ := (unitaryOrbit F a (n+1) x).2 hx.1 s
    exact ⟨g, hg⟩

end Langlands.Endoscopy.Tempered
