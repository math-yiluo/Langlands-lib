import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteReductionStatement
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois

/-! # Borel–Serre for inner forms from the torus normalizer -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj
open Langlands.GroupTheory.ContinuousH1

universe u

/-- The subgroups of `InnerFormTorusNormalizerStatement` give finiteness of `H¹` for the twisted
action over local fields of characteristic `0`. -/
theorem innerFormH1FiniteReduction : InnerFormH1FiniteReductionStatement.{u} := by
  intro hB F K _ _ _ _ hF G Z _ _ z hz c hcl hc
  have : CharZero F := by
    rcases hF with ⟨_, _, _, h⟩ | e | e
    · exact h
    · obtain ⟨e⟩ := e
      exact charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
    · obtain ⟨e⟩ := e
      exact charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
  obtain ⟨N, C, T, U, hN, hC, hT, hCN, hTC, hUC, hCnorm, hTnorm, hCT, hTU, hTUinf, hNC, hUnil,
    hUdiv, hTdiv, hTtors, h90, hall⟩ := hB F K G Z z hz c hcl hc
  exact InnerFormGalois.conclusion_of_hasFiniteH1 z c hz hc
    (hasFiniteH1_of_torusNormalizer (InnerFormGalois.hasFiniteCocycles F K hF)
      (InnerFormGalois.innerAct_isSmooth z c hz hc hcl) N C T U hN hC hT hCN hTC hUC hCnorm
      hTnorm hCT hTU hTUinf hNC hUnil hUdiv hTdiv hTtors h90 hall)

end Langlands.Endoscopy.LocalDuality
