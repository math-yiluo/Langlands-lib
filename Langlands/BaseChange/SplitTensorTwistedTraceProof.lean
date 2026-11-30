import Langlands.BaseChange.CyclicExternalTensorTrace
import Langlands.BaseChange.SplitMatchingHaar
import Langlands.BaseChange.SplitTensorTwistedTraceStatement
import Langlands.BaseChange.TwistedLocalGroupTransport

/-! # Twisted trace of a split tensor test -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.HarmonicAnalysis
open scoped TensorProduct

universe uF uV

/-- The split tensor trace follows from the cyclic external tensor trace by
transport along the group coordinates. -/
theorem splitTensorTwistedTrace : SplitTensorTwistedTraceStatement.{uF, uV} := by
  intro F _ _ _ _ n m μF _ μE _ hν V _ _ ρ hρ hTensor ψ φ hφ
  let G := GeneralLinear n F
  let GE := GeneralLinear n (Fin (m + 1) → F)
  let κ := splitGLCoordinates F n (m + 1)
  let : MeasurableSpace G := borel _
  let : MeasurableSpace GE := borel _
  let : BorelSpace G := ⟨rfl⟩
  let : BorelSpace GE := ⟨rfl⟩
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let := κ.symm.toHomeomorph.t2Space
  let := κ.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let := κ.symm.toHomeomorph.totallyDisconnectedSpace
  let : SecondCountableTopology G := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let π := FiniteTensor.external (fun _ : Fin (m + 1) => ρ)
  let hπ := FiniteTensor.isAdmissible_external (fun _ : Fin (m + 1) => ρ) (fun _ => hρ)
  let A := (splitTensorShift V (m + 1)).toLinearMap
  have hrep : splitTensorRep (l := m + 1) ρ = π.comp κ.toMonoidHom := by
    apply MonoidHom.ext
    intro g
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, splitTensorRep_tprod]
    change PiTensorProduct.tprod ℂ _ = π (κ g) (PiTensorProduct.tprod ℂ x)
    simp only [π, FiniteTensor.external_tprod, κ, splitGLCoordinates_apply]
  have hκ : MeasurePreserving κ μE (Measure.pi fun _ : Fin (m + 1) => μF) :=
    splitGLCoordinates_measurePreserving μF μE hν
  have hΦ : Hecke.TestFunction.pullback κ.symm.toHomeomorph φ = SchwartzBruhat.piTensor ψ := by
    ext x
    change φ (κ.symm x) = SchwartzBruhat.piTensor ψ x
    rw [hφ, splitTensor_apply, SchwartzBruhat.piTensor_apply]
    simp only [← splitGLCoordinates_apply]
    change (∏ i, ψ i (κ (κ.symm x) i)) = _
    rw [κ.apply_symm_apply]
  revert hTensor
  rw [hrep]
  intro hTensor
  have ht := twistedDistribution_comp_equiv κ μE π hπ hTensor A φ
  have hc := cyclicExternalTensorTrace G μF V ρ hρ m ψ
  simp only [hκ.map_eq, hΦ] at ht
  exact ht.trans hc

end Langlands.BaseChange
