import Langlands.Endoscopy.Tempered.WhittakerRayStatement
import Langlands.Endoscopy.Tempered.RegularRayProof
import Langlands.Endoscopy.Tempered.TorusSpectrumProof
import Langlands.Endoscopy.Tempered.ClassicalMatrixWeilProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian MeasureTheory

namespace OrbitRow
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V : Type} [AddCommGroup V] [Module F V] [TopologicalSpace V] [IsModuleTopology F V]
    [MulAction G V] {I O : Type*}

private theorem scale_weights (A : OrbitRow ν V) (D : CharacterGerm I V O) (s : Fˣ)
    (Λ : O → ℂ) (w : Fin A.count → ℂ) (c : ℂ) (hw : ∀ j, (A.term j).weight = c * w j)
    (hs : (A.withWeights w).RegularSlices D s Λ) :
    A.RegularSlices D s (fun r => c * Λ r) ∧
    ∀ n, A.ray D.dim s n = c • (A.withWeights w).ray D.dim s n := by
  constructor
  · intro r
    obtain ⟨U,ho,hk,j,a,m,hm,hr,hp,hj,he⟩ := hs r
    change Fin A.count at j
    refine ⟨U,ho,hk,j,a,m,hm,hr,hp,?_,he⟩
    change w j = Λ r * a at hj
    rw [hw, hj, mul_assoc]
  have hv : A.value = c • (A.withWeights w).value := by
    unfold value
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (A.term j).weight • (A.term j).integral = c • w j • (A.term j).integral
    rw [hw, mul_smul]
  intro n
  unfold ray
  rw [hv]
  ext φ
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  exact smul_comm _ _ _

end OrbitRow

theorem whittakerRay : WhittakerRayStatement := by
  intro p _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ μ V V' V₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    β β' β₁ β₂ C C₁ C₂ h e he W W₁ W₂ _ _ _ _ _ _ _ _ _ σ σ₁ σ₂ hσ h₁ h₂ Q H Δ hε
    G _ _ _ _ _ ν _ I O A D s r₀ Λ t δ w B Λ' ha hs hΛ
  have comp := (torusSpectrum T ψ μ C σ hσ).2.2.2.2 C₁ C₂ σ₁ σ₂ h₁ h₂ Δ hε
  rw [(torusSpectrum T ψ μ C σ hσ).2.2.2.1, (torusSpectrum T ψ μ C₁ σ₁ h₁).2.2.2.1,
    (torusSpectrum T ψ μ C₂ σ₂ h₂).2.2.2.1] at hε
  have hw (j : Fin A.count) : Δ.weight (t j) (δ j) =
      (Δ.epsilon : ℂ) * splittingWeight Δ (t j) (δ j) := by
    rw [hε]; exact (comp _ _).2
  obtain ⟨hs',hray⟩ := OrbitRow.scale_weights A D s Λ
    (fun j => w j * splittingWeight Δ (t j) (δ j))
    (Δ.epsilon : ℂ)
    (fun j => by rw [ha, hw, mul_left_comm]) hs
  refine ⟨hs', hray, ?_, ?_⟩
  · obtain ⟨_,_,_,j,_⟩ := hs r₀
    change Fin A.count at j
    obtain ⟨hzero, hcomp⟩ := comp (t j) (δ j)
    obtain ⟨L,hK,hW,_,hO,_⟩ := classicalMatrixWeil T ψ μ β β' β₁ β₂ C C₁ C₂ h e he
      (Δ.weight (t j) (δ j)) (splittingWeight Δ (t j) (δ j)) hzero hcomp
    have hreg : Λ' r₀ = normalizedNilpotentFactor L.Δw L.Δopp 1 := by
      dsimp only [Λ', normalizedNilpotentFactor]
      rw [hΛ, hW, hO, hw, mul_div_cancel_right₀ _ hzero]
    refine ⟨j,L,hK,hW,hO,hreg,?_⟩
    rw [hreg]
    exact (weilTransfer.2 ψ β β' L.qS L.q L.Q L.q' L.Q' L.e L.e'
      L.common L.extra L.εS L.εT L.εT' L.Δw L.Δs L.Δopp L.nonsingular
      L.decomp L.decomp' L.rescale L.rescale' L.related L.whittaker L.opposite).2 hK.1 hK.2
  · intro _ _ _ _ _ _ b χ ht hd hc hi hN hr hl
    exact regularRay A D s Λ' χ ht hd hc hi hN hr hl hs'

end Langlands.Endoscopy.Tempered
