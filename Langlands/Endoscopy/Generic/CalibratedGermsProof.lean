import Langlands.Endoscopy.Generic.CalibratedGerms
import Langlands.Endoscopy.Generic.GermGeometryProof
import Langlands.Endoscopy.Tempered.WhittakerRayProof
import Langlands.Endoscopy.Tempered.DiscriminantRayProof

/-! # The Whittaker and Fourier factors cancel in the germ comparison -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered LocalClassField

universe g h i j v w o p k l r s u

/-- The Whittaker weights on the source row give a germ comparison with
unit product of the Fourier transfer factor and the chosen orbit weight. -/
theorem calibratedGerms : CalibratedGermsStatement.{g,h,i,j,v,w,o,p,k,l,r,s,u} := by
  intro p₀ _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ dF G _ _ _ _ _ _ _ _ _ μ _ H _ _ _ _ _ _ _ _ _ ν _
    I J π σ O _ P _ A B _ _ _ _ U χ U' χ' a₀ b b' f f' R X Z M rank q₀ c L L'
    V₁ V₂ _ _ _ _ _ _ _ _ _ _ β₁ β₂ C C₁ C₂ hC e he
    W W₁ W₂ _ _ _ _ _ _ _ _ _ τ τ₁ τ₂ hτ hτ₁ hτ₂ Q Q' Δ hε
    Λ t δ w X₀ Λ' hw hs hΛ hA hB hU hU' hv hi hd hd' hM hc hnorm hshift hz

  obtain ⟨hSlices, -, ⟨_, forms, hK, -, -, hΔ, hsign⟩, -⟩ :=
    whittakerRay T ψ dF A.β B.β β₁ β₂ C C₁ C₂ hC e he τ τ₁ τ₂ hτ hτ₁ hτ₂ Δ hε
      (X q₀) A.D c a₀ Λ t δ w hw hs hΛ

  have hRay : CommonRay X Z A.D.dim B.D.dim q₀ c := by
    let := L.ring
    let := L.algebra
    let := L'.ring
    let := L'.algebra
    exact discriminantRay X Z A.D.dim B.D.dim q₀ c hshift

  obtain ⟨ha, hb, D, hDA, hDB, hDr, hDΔ, hDt, -, hDL⟩ :=
    germGeometry ψ μ ν π σ A B U χ U' χ' a₀ forms Λ' f f' X Z M rank q₀ c
      hA hB hU hU' hK hΔ hv hi hd hd' hM hc hnorm hRay hSlices hz
  refine ⟨ha, hb, D, hDA, hDB, hDr, hDΔ, hDt, hDL, ?_⟩
  rw [hDA, hDB, hDr, hDΔ]
  exact hsign

end Langlands.Endoscopy.Generic
