import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedCharacter.Devissage
import Langlands.BaseChange.TwistedLeviInductionFiniteLength
import Langlands.BaseChange.TwistedLeviJacquetMackeyStatement
import Langlands.BaseChange.TwistedLeviTransferUniverse

/-! # Trace transfers on finite-length relative inductions -/

noncomputable section

set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis MeasureTheory

universe u v z w

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [Algebra F E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [IsModuleTopology F E]
  {n : ℕ} (σ : E ≃ₐ[F] E) {B C : BlockShape n}
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]

omit [Field F] [TopologicalSpace F] [Algebra F E] [IsModuleTopology F E] in
private theorem levi_firstCountable (B : BlockShape n) : FirstCountableTopology (B.Levi E) := by
  let : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) E) :=
    fun i => LocalFieldTopology.generalLinear_secondCountableTopology E (B.size i)
  let : SecondCountableTopology (B.Levi E) := inferInstance
  infer_instance

/-- The same transfer on a Levi product works for any carrier universe. -/
theorem isLeviInductionTransfer_changeUniverse
    [MeasurableSpace (C.Levi E)] [BorelSpace (C.Levi E)] [T2Space (C.Levi E)]
    [LocallyCompactSpace (C.Levi E)] [TotallyDisconnectedSpace (C.Levi E)]
    (ν : Measure (C.Levi E)) [ν.IsHaarMeasure]
    (CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.Levi E))
    (hCT : IsLeviInductionTransfer.{u, v, z} σ B μ C ν CT) :
    IsLeviInductionTransfer.{u, v, w} σ B μ C ν CT := by
  let : NonarchimedeanGroup (C.Levi E) := (LocalFieldData.ofInstances E).leviNonarchimedean C
  let := levi_firstCountable (E := E) C
  exact isLeviInductionTransfer_of_firstCountable.{u, v, z, w} σ μ ν CT hCT

/-- Twisted induction of an admissible finite-length pair of any carrier universe lies in
the span of inductions of irreducible pairs from the given refinement. -/
theorem relInduced_twistedDistribution_mem_span
    (C : ProperRefinement E B)
    [MeasurableSpace (C.1.Levi E)] [BorelSpace (C.1.Levi E)] [T2Space (C.1.Levi E)]
    [LocallyCompactSpace (C.1.Levi E)] [TotallyDisconnectedSpace (C.1.Levi E)]
    (ν : Measure (C.1.Levi E)) [ν.IsHaarMeasure]
    {CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.1.Levi E)}
    (hCT : IsLeviInductionTransfer.{u, v, z} σ B μ C.1 ν CT)
    {X : Type w} [AddCommGroup X] [Module ℂ X]
    (Ξ : Representation ℂ (C.1.Levi E) X) (hΞ : IsAdmissible Ξ)
    (hΞlen : (SmoothRep.of Ξ hΞ.1).HasFiniteLength)
    (A : Ξ.Equiv (Ξ.comp (leviAut σ C.1).toMonoidHom))
    (hI : IsAdmissible (Induction.smoothInduced (relParabolic E B C.1)
      (Ξ.comp (relProjection E B C.1)))) :
    twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B C.1 Ξ A).toLinearMap ∈
      Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C) := by
  have hCT' := isLeviInductionTransfer_changeUniverse.{u, v, z, w} σ μ ν CT hCT
  rw [← hCT' X Ξ hΞ A hI]
  let precomp : Distribution (C.1.Levi E) →ₗ[ℂ] Distribution (B.Levi E) :=
    LinearMap.lcomp ℂ ℂ CT
  let U := (Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C)).comap precomp
  change twistedDistribution ν Ξ hΞ A.toLinearMap ∈ U
  let : NonarchimedeanGroup (C.1.Levi E) := (LocalFieldData.ofInstances E).leviNonarchimedean C.1
  let := levi_firstCountable (E := E) C.1
  obtain ⟨Y, hY, ⟨e⟩⟩ :=
    exists_admissible_smoothRep_equiv_of_firstCountable.{v, w, z} Ξ hΞ
  let A' := leviIntertwinerTransport σ C.1 A e
  have htr : twistedDistribution ν Y.representation hY A'.toLinearMap =
      twistedDistribution ν Ξ hΞ A.toLinearMap :=
    twistedDistribution_eq_of_equivalent ν hΞ hY e A.toLinearMap
  have hYlen : (SmoothRep.of Y.representation hY.1).HasFiniteLength :=
    Derivative.hasFiniteLength_of_equiv (A := SmoothRep.of Ξ hΞ.1)
      (B := SmoothRep.of Y.representation hY.1) e hΞlen
  rw [← htr]
  refine twistedDistribution_mem_of_finiteLength.{v, z} ν (leviAut σ C.1) U
    (SmoothRep.of Y.representation hY.1) hY hYlen A' ?_
  intro S hS hSirr _ AS
  let hSI := relInduced_isAdmissible C.2.1 S.representation hS
  change twistedDistribution ν S.representation hS AS.toLinearMap ∘ₗ CT ∈
    Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C)
  rw [hCT S S.representation hS AS hSI]
  exact Submodule.subset_span ⟨S, inferInstance, inferInstance, S.representation, hS, hSirr,
    AS, hSI, rfl⟩

omit [TopologicalSpace F] [IsModuleTopology F E] in
/-- Precomposition with the Jacquet lift gives the trace on the relative quotient. -/
theorem twistedDistribution_comp_leviJacquetTransfer
    [MeasurableSpace (C.Levi E)] [BorelSpace (C.Levi E)] [T2Space (C.Levi E)]
    [LocallyCompactSpace (C.Levi E)] [TotallyDisconnectedSpace (C.Levi E)]
    (ν : Measure (C.Levi E)) [ν.IsHaarMeasure]
    (hCB : C.parabolic E ≤ B.parabolic E)
    {L : SchwartzBruhat (C.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)}
    (hL : IsLeviJacquetTransfer.{u, v, z} σ hCB μ ν L)
    {X : Type w} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ (B.Levi E) X) (hρ : IsAdmissible ρ)
    (hρlen : (SmoothRep.of ρ hρ.1).HasFiniteLength)
    (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)) :
    let J := relJacquet hCB ρ
    let AJ := relJacquetSigmaIntertwiner σ hCB A
    ∃ (hJ : IsAdmissible J) (_ : (SmoothRep.of J hJ.1).HasFiniteLength),
      twistedDistribution μ ρ hρ A.toLinearMap ∘ₗ L =
        twistedDistribution ν J hJ AJ.toLinearMap := by
  let : NonarchimedeanGroup (B.Levi E) := (LocalFieldData.ofInstances E).leviNonarchimedean B
  let := levi_firstCountable (E := E) B
  have hL' := isLeviJacquetTransfer_of_firstCountable.{u, v, z, w} σ μ ν hCB L hL
  obtain ⟨hJ, hJlen, _⟩ := hL' 0 X ρ hρ hρlen A
  refine ⟨hJ, hJlen, LinearMap.ext fun f => ?_⟩
  obtain ⟨_, _, h⟩ := hL' f X ρ hρ hρlen A
  exact h

omit [TopologicalSpace F] [IsModuleTopology F E] in
/-- The Jacquet trace comparison with a supplied admissibility proof for the quotient. -/
theorem twistedDistribution_comp_leviJacquetTransfer_eq
    [MeasurableSpace (C.Levi E)] [BorelSpace (C.Levi E)] [T2Space (C.Levi E)]
    [LocallyCompactSpace (C.Levi E)] [TotallyDisconnectedSpace (C.Levi E)]
    (ν : Measure (C.Levi E)) [ν.IsHaarMeasure]
    (hCB : C.parabolic E ≤ B.parabolic E)
    {L : SchwartzBruhat (C.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)}
    (hL : IsLeviJacquetTransfer.{u, v, z} σ hCB μ ν L)
    {X : Type w} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ (B.Levi E) X) (hρ : IsAdmissible ρ)
    (hρlen : (SmoothRep.of ρ hρ.1).HasFiniteLength)
    (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom))
    (hJ : IsAdmissible (relJacquet hCB ρ)) :
    twistedDistribution μ ρ hρ A.toLinearMap ∘ₗ L =
      twistedDistribution ν (relJacquet hCB ρ) hJ
        (relJacquetSigmaIntertwiner σ hCB A).toLinearMap := by
  obtain ⟨_, _, h⟩ :=
    twistedDistribution_comp_leviJacquetTransfer.{u, v, z, w}
      (B := B) (C := C) σ μ ν hCB hL ρ hρ hρlen A
  exact h

/-- Precomposition with the two test transfers computes the twisted trace of induction
of the actual relative Jacquet module of an admissible finite-length pair. -/
theorem twistedDistribution_comp_leviTransfers
    [MeasurableSpace (C.Levi E)] [BorelSpace (C.Levi E)] [T2Space (C.Levi E)]
    [LocallyCompactSpace (C.Levi E)] [TotallyDisconnectedSpace (C.Levi E)]
    (ν : Measure (C.Levi E)) [ν.IsHaarMeasure]
    (hCB : C.parabolic E ≤ B.parabolic E)
    {CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.Levi E)}
    {L : SchwartzBruhat (C.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)}
    (hCT : IsLeviInductionTransfer.{u, v, z} σ B μ C ν CT)
    (hL : IsLeviJacquetTransfer.{u, v, z} σ hCB μ ν L)
    {X : Type w} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ (B.Levi E) X) (hρ : IsAdmissible ρ)
    (hρlen : (SmoothRep.of ρ hρ.1).HasFiniteLength)
    (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)) :
    let J := relJacquet hCB ρ
    let AJ := relJacquetSigmaIntertwiner σ hCB A
    ∃ (hJ : IsAdmissible J) (_ : (SmoothRep.of J hJ.1).HasFiniteLength)
      (hIJ : IsAdmissible (Induction.smoothInduced (relParabolic E B C)
        (J.comp (relProjection E B C)))),
      twistedDistribution μ ρ hρ A.toLinearMap ∘ₗ (L ∘ₗ CT) =
        twistedDistribution μ _ hIJ (relInducedSigmaIntertwiner σ B C J AJ).toLinearMap := by
  let J := relJacquet hCB ρ
  let AJ := relJacquetSigmaIntertwiner σ hCB A
  obtain ⟨hJ, hJlen, htr⟩ :=
    twistedDistribution_comp_leviJacquetTransfer.{u, v, z, w} σ μ ν hCB hL ρ hρ hρlen A
  let hIJ := relInduced_isAdmissible hCB J hJ
  have hCT' := isLeviInductionTransfer_changeUniverse.{u, v, z, w} σ μ ν CT hCT
  refine ⟨hJ, hJlen, hIJ, ?_⟩
  calc
    _ = (twistedDistribution μ ρ hρ A.toLinearMap ∘ₗ L) ∘ₗ CT :=
      (LinearMap.comp_assoc _ _ _).symm
    _ = twistedDistribution ν J hJ AJ.toLinearMap ∘ₗ CT :=
      congrArg (fun d : Distribution (C.Levi E) => d ∘ₗ CT) htr
    _ = _ := hCT' _ J hJ AJ hIJ

end Langlands.BaseChange.TwistedLeviPaleyWiener
