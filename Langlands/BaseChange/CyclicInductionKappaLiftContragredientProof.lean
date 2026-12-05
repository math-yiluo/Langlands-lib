import Langlands.BaseChange.CyclicInductionKappaLiftContragredientStatement
import Langlands.BaseChange.KappaLiftContragredientTrace
import Langlands.BaseChange.KappaLiftInversionMatching
import Langlands.BaseChange.CyclicInductionRestriction
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.Smooth.Contragredient.AdmissibleDualityProof
import Langlands.Topology.LocallyProfiniteProof

/-!
# Proof: the contragredient of a `κ`-lift is a `κ`-lift of the contragredient

Henniart–Herb (1995), 4.5, Proposition (c). If `π` is a `κ`-lift of `τ` with operator `A` and
constant `c`, then `π̌` is a `κ`-lift of `τ̌` with operator `ℓ ↦ ℓ ∘ A` and constant `c κ(ε)`,
`ε = inversionSignUnit F d m = (−1)^{m² d(d−1)/2}`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

/-- Henniart–Herb 4.5, Proposition (c). -/
theorem cyclicInductionKappaLiftContragredient :
    CyclicInductionKappaLiftContragredientStatement.{u, v, uV, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hσ hm κ hκc hκ b e₀ he₀ hfix W _ _ τ hτ V _ _ π hπ
    A c hτi hπi hlift
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  obtain ⟨hc, hA, htr⟩ := hlift
  have hcofG : ∀ K : OpenSubgroup (GeneralLinear (m * d) F),
      ∃ L : OpenSubgroup (GeneralLinear (m * d) F),
        IsCompact (L : Set (GeneralLinear (m * d) F)) ∧ L ≤ K := fun K =>
    ((Topology.LocallyProfiniteProof.vanDantzig (GeneralLinear (m * d) F)).mp
      Topology.isLocallyProfinite_of_mathlib).2 K K.mem_nhds_one
  have hcofH : ∀ K : OpenSubgroup (GeneralLinear m E),
      ∃ L : OpenSubgroup (GeneralLinear m E),
        IsCompact (L : Set (GeneralLinear m E)) ∧ L ≤ K := fun K =>
    ((Topology.LocallyProfiniteProof.vanDantzig (GeneralLinear m E)).mp
      Topology.isLocallyProfinite_of_mathlib).2 K K.mem_nhds_one
  have hτ' := isAdmissible_smoothContragredient_of_compact_cofinal hcofH τ hτ
  have hπ' := isAdmissible_smoothContragredient_of_compact_cofinal hcofG π hπ
  set ε : ℂ := ((κ (inversionSignUnit F d m) : Circle) : ℂ) with hε
  refine ⟨hτ', hπ', kappaTranspose hπ.1 hA, c * ε, mul_ne_zero hc (Circle.coe_ne_zero _),
    hA.kappaTranspose hπ.1, ?_⟩
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m E) := borel _
  have : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  intro μG _ μH _ φ f hφ hf hmatch
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (m * d)
  have := LocalFieldTopology.generalLinear_secondCountableTopology E m
  have : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  have : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μH
  have : μG.InnerRegular := inferInstance
  have : μH.InnerRegular := inferInstance
  have : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F (m * d) μG
  have : μH.IsMulRightInvariant := generalLinear_haar_rightInvariant E m μH
  have : μG.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μG
  have : μH.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μH
  have hι : Continuous (restrictionEmbedding b m) := by
    have := LocalFieldTopology.t2Space F
    have := LocalFieldTopology.t2Space E
    exact (isClosedEmbedding_restrictionEmbedding b).continuous
  have hφ' : IsRegularSupported
      (Hecke.TestFunction.inversion φ : GeneralLinear (m * d) F → ℂ) := by
    intro g hg
    have h1 := isRegularSemisimple_inv (hφ g⁻¹ hg)
    rwa [inv_inv] at h1
  have hf' : ∀ h : GeneralLinear m E,
      ((ε • Hecke.TestFunction.inversion f : SchwartzBruhat (GeneralLinear m E)) :
        GeneralLinear m E → ℂ) h ≠ 0 →
      IsRegularSemisimple (restrictionEmbedding b m h) := by
    intro h hh
    have h0 : f h⁻¹ ≠ 0 := fun h0 => hh (by
      change ε * f h⁻¹ = 0
      rw [h0, mul_zero])
    have h1 := isRegularSemisimple_inv (hf h⁻¹ h0)
    rwa [map_inv, inv_inv] at h1
  have hmatch' : AreKappaMatching b κ σ₀ e₀ μG μH (Hecke.TestFunction.inversion φ)
      ((ε • Hecke.TestFunction.inversion f : SchwartzBruhat (GeneralLinear m E)) :
        GeneralLinear m E → ℂ) :=
    AreKappaMatching.inversion hσ b hι κ hκ e₀ hmatch (fun _ => rfl) (fun _ => rfl)
  rw [twistedDistribution_kappaTranspose μG hπ hπ' hA φ,
    Character.distribution_smoothContragredient μH τ hτ hτ' f,
    htr μG μH _ _ hφ' hf' hmatch', map_smul, smul_eq_mul]
  ring

end Langlands.BaseChange
