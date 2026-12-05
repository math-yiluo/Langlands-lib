import Langlands.BaseChange.KappaTwistedTemperedTraceVanishingStatement
import Langlands.BaseChange.CyclicInductionInducedIntertwiner
import Langlands.BaseChange.TwistedCharacter.DeterminantTwistTraceFamily
import Langlands.BaseChange.TwistedCharacter.ExponentGrouping
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Representation.Smooth.SmallRealizationProof

/-! # Continuation of determinant-twisted trace vanishing from the tempered spectrum -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis MeasureTheory PadicField.TopologicalData
open Induction

universe u v uW uV

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem kappaTwistedTrace_eq_zero_of_tempered_padic
    {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
    {n : ℕ} (hn : 0 < n) (κ : E.Carrierˣ →* Circle)
    (hκ : letI := T.topology; Continuous κ) :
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
        ρ.IsIrreducible → T.IsTempered ρ →
        ∀ A : Module.End ℂ W, IsKappaIntertwiner κ ρ A → twistedDistribution μ ρ hρ A f = 0) →
      ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GeneralLinear n E.Carrier) V) (hπ : IsAdmissible π),
        π.IsIrreducible → ∀ A : Module.End ℂ V, IsKappaIntertwiner κ π A →
          twistedDistribution μ π hπ A f = 0 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup n
  intro _ _ _ _ _ μ _ f hzero V _ _ π hπ hirr A hA
  have hχ : IsOpen ((Circle.toUnits.comp κ).ker : Set E.Carrierˣ) := by
    convert (isLocallyConstant_circleCharacter κ hκ).isOpen_fiber (1 : ℂ) using 1
    ext x
    exact Units.val_eq_one.symm
  let χ : SmoothCharacter ℂ E.Carrierˣ := ⟨Circle.toUnits.comp κ, hχ⟩
  have hχu (x : E.Carrierˣ) : ‖(χ.toMonoidHom x : ℂ)‖ = 1 := Circle.norm_coe (κ x)
  let χn := smoothDeterminantCharacter T χ n
  let Aπ : (twist χn π).IntertwiningMap π :=
    A.intertwiningMap_of_isIntertwiningMap _ _ fun g x => by
      change A ((χn g : ℂ) • π g x) = π g (A x)
      rw [map_smul]
      exact (LinearMap.congr_fun (hA.2 g) x).symm
  have hAπ : Aπ ≠ 0 := fun h => hA.1 (congrArg Representation.IntertwiningMap.toLinearMap h)
  let : π.IsIrreducible := hirr
  let : (twist χn π).IsIrreducible := (isIrreducible_twist_iff _ _).mpr hirr
  let eAπ := Aπ.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero Aπ).resolve_right hAπ)
  let πSmooth := SmoothRep.of π hπ.1
  let πLarge := πSmooth.universeLift.{v}
  let eπ := πSmooth.universeLiftEquiv.{v}
  have hπLarge : πLarge.IsAdmissible := isAdmissible_of_equiv eπ hπ
  have hπLargeIrr : πLarge.IsIrreducible := (isIrreducible_iff_of_equiv eπ).mp hirr
  let ALarge := ((twistEquiv χn eπ).symm.trans eAπ).trans eπ
  let L := LinearMap.ker (Module.Dual.eval ℂ (SchwartzBruhat (GeneralLinear n E.Carrier)) f)
  have hmem := determinantStableLanglandsTraceSpan.{v,uV} T χ hχu hn μ L ?_
    πLarge hπLarge hπLargeIrr ALarge
  · have hv := LinearMap.mem_ker.mp hmem
    change twistedDistribution μ πLarge.representation hπLarge ALarge.toLinearMap f = 0 at hv
    rwa [show ALarge.toLinearMap = eπ.toLinearEquiv.conj A from rfl,
      twistedDistribution_eq_of_equivalent μ hπ hπLarge eπ] at hv
  intro t B
  let C := t.shape
  let R (i : Fin C.length) := (t.blocks i).representation
  let δ := T.leviHalfModulus C
  let hδ := T.isOpen_ker_leviHalfModulus C
  let hχn := isOpen_ker_smoothDeterminantCharacter T χ n
  let hR := temperedDatum_blocks_isAdmissible T t
  obtain ⟨q, hq⟩ := characterFamilyTrace_regular C id R χ.toMonoidHom B δ hδ hχn μ hR f
  have hq0 : q = 0 := by
    apply Plancherel.finiteLaurent_eq_zero_of_eval_unitary
    intro c
    let z (i : Fin C.length) : ℂˣ := Circle.toUnits (c i)
    change Plancherel.finiteLaurentEvaluation z q = 0
    rw [← hq z]
    let η (i : Fin C.length) := determinantUnramified E.Carrier (C.size i) (z i)
    let hη (i : Fin C.length) := isOpen_ker_determinantUnramified E.Carrier (C.size i) (z i)
    let Δ (i : Fin C.length) := (t.blocks i).twist (η i) (hη i)
    have hΔirr (i : Fin C.length) : (Δ i).representation.IsIrreducible :=
      (isIrreducible_twist_iff _ _).mpr (t.irreducible i)
    have hΔtemp (i : Fin C.length) : T.IsTempered (Δ i).representation := by
      let := T.generalLinearTopologicalGroup (C.size i)
      let := T.centralQuotientMeasurableSpace (C.size i)
      intro ν _
      exact isTemperedModCenter_unitaryTwist (η i) (hη i)
        (norm_determinantUnramified _ _ _ (Circle.norm_coe (c i))) ν (t.tempered i ν)
    have hI := normalizedProduct_irreducible_tempered T hn C Δ hΔirr hΔtemp
    let ψ := leviUnramified E.Carrier C id z
    let Ξ := twist ψ (familyInducing C R δ)
    let I := smoothInduced (C.parabolic E.Carrier) (Ξ.comp (C.leviProjection E.Carrier))
    let AI : (twist χn I).Equiv I :=
      inducedCharacterTwistEquiv (C.parabolic E.Carrier) (C.leviProjection E.Carrier) Ξ χn hχn
        (blockTwistTensor C R χ.toMonoidHom B) (blockTwistTensor_relation C R χ.toMonoidHom B δ ψ)
    have hIa : IsAdmissible I := isAdmissible_familyInduced C id R δ hδ hR z
    have hIequiv : Nonempty (I.Equiv (T.normalizedProductInduced C fun i => (Δ i).representation)) :=
      nonempty_familyInduced_equiv C id R δ z
    obtain ⟨eI⟩ := hIequiv
    have hIirr : I.IsIrreducible := (isIrreducible_iff_of_equiv eI).mpr hI.1
    have hItemp : T.IsTempered I := (T.isTempered_iff_of_equiv eI).mpr hI.2
    have := T.generalLinearSecondCountableTopology n
    obtain ⟨J, hJirr, ⟨eJ⟩⟩ :=
      exists_irreducible_smoothRep_equiv_of_separable.{v,max v uV,uW}
        (SmoothRep.of I hIa.1) hIirr
    have hJ : J.IsAdmissible := isAdmissible_of_equiv eJ hIa
    let AJ := ((twistEquiv χn eJ).symm.trans AI).trans eJ
    change twistedDistribution μ I hIa AI.toLinearMap f = 0
    rw [← twistedDistribution_eq_of_equivalent μ hIa hJ eJ]
    change twistedDistribution μ J.representation hJ AJ.toLinearMap f = 0
    by_cases hAJ : AJ.toLinearMap = 0
    · have hJzero := twistedDistribution_smul μ J.representation hJ (0 : ℂ) AJ.toLinearMap
      rw [zero_smul, zero_smul] at hJzero
      rw [hAJ, hJzero, LinearMap.zero_apply]
    · exact hzero J J.representation hJ hJirr ((T.isTempered_iff_of_equiv eJ).mp hItemp)
        AJ.toLinearMap ⟨hAJ, rep_comp_characterTwistEquiv χn AJ⟩
  obtain ⟨Astd, hAstd⟩ := exists_standardCharacterTrace_eq_familyTrace T χ t μ B
  refine ⟨Astd, LinearMap.mem_ker.mpr ?_⟩
  change twistedDistribution μ t.standardModule.representation (temperedStandard_isAdmissible T t)
    Astd.toLinearMap f = 0
  rw [hAstd, hq, hq0, map_zero]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Vanishing of the `κ`-twisted traces of a test function on all irreducible tempered
representations implies vanishing on all irreducible admissible representations, with
independent carrier universes for the hypothesis and the conclusion. -/
theorem kappaTwistedTemperedTraceVanishing :
    KappaTwistedTemperedTraceVanishingStatement.{u,uW,uV} := by
  intro F _ _ _ _ _ n _ hn _ κ hκ _ μ hμ f hzero V _ _ π hπ hirr A hA
  let T := CharZeroLocalField.topologicalData F
  let mG : MeasurableSpace (GeneralLinear n F) := borel _
  let := mG
  have bG : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  exact @kappaTwistedTrace_eq_zero_of_tempered_padic.{u,uW,uV}
    (CharZeroLocalField.residueChar F) _ (CharZeroLocalField.padicField F) T n hn κ hκ
    (LocalFieldTopology.generalLinear_t2Space F n)
    (LocalFieldTopology.generalLinear_locallyCompactSpace F n)
    (LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n)
    mG bG μ hμ f
    (fun W _ _ ρ hρ hI htemp A hA =>
      hzero W ρ hρ hI ((isTemperedRep_iff_isTempered T ρ).mpr htemp) A hA) V _ _ π hπ hirr A hA

end Langlands.BaseChange
