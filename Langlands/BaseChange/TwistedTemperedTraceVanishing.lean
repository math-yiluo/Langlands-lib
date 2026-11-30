import Langlands.BaseChange.TwistedCharacter.ExponentGrouping
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Representation.Smooth.SmallRealizationProof
import Langlands.Representation.Twist.UnitaryModCenterProof

/-! # Continuation of twisted trace vanishing from the tempered spectrum -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis MeasureTheory PadicField.TopologicalData

universe u v uW uV

section Padic

variable {F : Type u} [Field F] [TopologicalSpace F] {p : ℕ} [Fact p.Prime]
  {E : PadicField.{v} p} [Algebra F E.Carrier] (T : E.TopologicalData)
  (hModule : letI := T.topology; IsModuleTopology F E.Carrier)
  (σ : E.Carrier ≃ₐ[F] E.Carrier) {n d : ℕ}

include hModule in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem twistedDistribution_eq_zero_of_tempered_padic
    (hn : 0 < n) (hd : 0 < d) (hσ : σ ^ d = 1) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure]
      (f : SchwartzBruhat (GeneralLinear n E.Carrier)),
      (∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
        (ρ : Representation ℂ (GeneralLinear n E.Carrier) W) (hρ : IsAdmissible ρ),
        ρ.IsIrreducible → T.IsTempered ρ → ∀ A : SigmaIntertwiner σ n ρ,
          twistedDistribution μ ρ hρ A.toLinearMap f = 0) →
      ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GeneralLinear n E.Carrier) V) (hπ : IsAdmissible π),
        π.IsIrreducible → ∀ A : SigmaIntertwiner σ n π,
          twistedDistribution μ π hπ A.toLinearMap f = 0 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := hModule
  let := T.generalLinearTopologicalGroup n
  intro _ _ _ _ _ μ _ f hzero V _ _ π hπ hirr A
  let L := LinearMap.ker (Module.Dual.eval ℂ (SchwartzBruhat (GeneralLinear n E.Carrier)) f)
  let πSmooth := SmoothRep.of π hπ.1
  let πLarge := πSmooth.universeLift.{v}
  let eπ := πSmooth.universeLiftEquiv.{v}
  have hπLarge : πLarge.IsAdmissible := isAdmissible_of_equiv eπ hπ
  have hπLargeIrr : πLarge.IsIrreducible := (isIrreducible_iff_of_equiv eπ).mp hirr
  let ALarge := SigmaIntertwiner.transport (σ := σ) A eπ
  have hmem := stableLanglandsTraceSpan.{u,v,uV} F p E T hModule σ n hn μ L ?_
    πLarge hπLarge hπLargeIrr ALarge
  · have hv := LinearMap.mem_ker.mp hmem
    change twistedDistribution μ πLarge.representation hπLarge ALarge.toLinearMap f = 0 at hv
    rwa [show ALarge.toLinearMap = eπ.toLinearEquiv.conj A.toLinearMap from rfl,
      twistedDistribution_eq_of_equivalent μ hπ hπLarge eπ] at hv
  intro t B
  let C := t.shape
  let R (i : Fin C.length) := (t.blocks i).representation
  let κ := T.leviHalfModulus C
  let hκ := T.isOpen_ker_leviHalfModulus C
  let hκσ := leviHalfModulus_leviAut_padic T hModule σ C
  let hR := temperedDatum_blocks_isAdmissible T t
  let trace (z : Fin C.length → ℂˣ) := unramifiedFamilyTrace σ C id R B κ hκ hκσ μ hR z
  obtain ⟨q, hq⟩ := unramifiedFamilyTrace_regular σ C id R B κ hκ hκσ μ hd hσ hR
    t.irreducible f
  have hq0 : q = 0 := by
    apply Plancherel.finiteLaurent_eq_zero_of_eval_unitary
    intro c
    let z (i : Fin C.length) : ℂˣ := Circle.toUnits (c i)
    change Plancherel.finiteLaurentEvaluation z q = 0
    rw [← hq z]
    let χ (i : Fin C.length) := determinantUnramified E.Carrier (C.size i) (z i)
    let hχ (i : Fin C.length) := isOpen_ker_determinantUnramified E.Carrier (C.size i) (z i)
    let Δ (i : Fin C.length) := (t.blocks i).twist (χ i) (hχ i)
    have hΔirr (i : Fin C.length) : (Δ i).representation.IsIrreducible :=
      (isIrreducible_twist_iff _ _).mpr (t.irreducible i)
    have hΔtemp (i : Fin C.length) : T.IsTempered (Δ i).representation := by
      let := T.generalLinearTopologicalGroup (C.size i)
      let := T.centralQuotientMeasurableSpace (C.size i)
      intro ν _
      exact isTemperedModCenter_unitaryTwist (χ i) (hχ i)
        (norm_determinantUnramified _ _ _ (Circle.norm_coe (c i))) ν (t.tempered i ν)
    have hI := normalizedProduct_irreducible_tempered T hn C Δ hΔirr hΔtemp
    let Ξ := twist (leviUnramified E.Carrier C id z) (familyInducing C R κ)
    let ΞB := twistTwistedIntertwiner (leviAut σ C) (leviUnramified E.Carrier C id z)
      (leviUnramified_leviAut E.Carrier C id σ z) (familyInducingIntertwiner σ C R B κ hκσ)
    let I := Induction.smoothInduced (C.parabolic E.Carrier) (Ξ.comp (C.leviProjection E.Carrier))
    let AI := TwistedPaleyWiener.inducedSigmaIntertwiner σ C Ξ ΞB
    have hIa : IsAdmissible I := isAdmissible_familyInduced C id R κ hκ hR z
    have hIequiv : Nonempty (I.Equiv (T.normalizedProductInduced C fun i => (Δ i).representation)) :=
      nonempty_familyInduced_equiv C id R κ z
    obtain ⟨eI⟩ := hIequiv
    have hIirr : I.IsIrreducible := (isIrreducible_iff_of_equiv eI).mpr hI.1
    have hItemp : T.IsTempered I := (T.isTempered_iff_of_equiv eI).mpr hI.2
    have := T.generalLinearSecondCountableTopology n
    obtain ⟨J, hJirr, ⟨eJ⟩⟩ :=
      exists_irreducible_smoothRep_equiv_of_separable.{v,max v uV,uW}
        (SmoothRep.of I hIa.1) hIirr
    have hJ : J.IsAdmissible := isAdmissible_of_equiv eJ hIa
    let AJ := SigmaIntertwiner.transport (σ := σ) AI eJ
    have hz := hzero J J.representation hJ hJirr ((T.isTempered_iff_of_equiv eJ).mp hItemp) AJ
    change trace z f = 0
    change twistedDistribution μ I hIa AI.toLinearMap f = 0
    rw [← twistedDistribution_eq_of_equivalent μ hIa hJ eJ]
    exact hz
  apply LinearMap.mem_ker.mpr
  change twistedDistribution μ t.standardModule.representation (temperedStandard_isAdmissible T t)
    (temperedStandardSigmaIntertwiner T hModule σ t B).toLinearMap f = 0
  rw [standardTrace_eq_standardFamilyTrace T hModule σ t μ B]
  change trace (fun i => realPowerParameter T (t.exponent i)) f = 0
  rw [hq, hq0, map_zero]

end Padic

section LocalField

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
  {n d : ℕ} [mG : MeasurableSpace (GeneralLinear n E)] [bG : BorelSpace (GeneralLinear n E)]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Vanishing of a compactly supported twisted trace test on all irreducible tempered
representations implies vanishing on all irreducible admissible representations. The
carrier universes for the tests and the conclusion are independent. -/
theorem twistedDistribution_eq_zero_of_tempered
    (σ : E ≃ₐ[F] E) (hn : 0 < n) (hd : 0 < d) (hσ : σ ^ d = 1)
    (μ : Measure (GeneralLinear n E)) [hμ : μ.IsHaarMeasure] (f : SchwartzBruhat (GeneralLinear n E))
    (hzero : ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear n E) W) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible → IsTemperedRep ρ → ∀ A : SigmaIntertwiner σ n ρ,
        twistedDistribution μ ρ hρ A.toLinearMap f = 0)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n E) V) (hπ : IsAdmissible π)
    (hirr : π.IsIrreducible) (A : SigmaIntertwiner σ n π) :
    twistedDistribution μ π hπ A.toLinearMap f = 0 := by
  let T := CharZeroLocalField.topologicalData E
  let : Algebra F (CharZeroLocalField.padicField E).Carrier := ‹Algebra F E›
  exact @twistedDistribution_eq_zero_of_tempered_padic.{u,v,uW,uV}
    F _ _ (CharZeroLocalField.residueChar E) _ (CharZeroLocalField.padicField E) _ T
    ‹IsModuleTopology F E› σ n d hn hd hσ
    (LocalFieldTopology.generalLinear_t2Space E n)
    (LocalFieldTopology.generalLinear_locallyCompactSpace E n)
    (LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n)
    mG bG μ hμ f
    (fun W _ _ ρ hρ hirr htemp A =>
      hzero W ρ hρ hirr ((isTemperedRep_iff_isTempered T ρ).mpr htemp) A) V _ _ π hπ hirr A

end LocalField

end Langlands.BaseChange
