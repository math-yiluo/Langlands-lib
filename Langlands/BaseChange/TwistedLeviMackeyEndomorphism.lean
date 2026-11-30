import Langlands.BaseChange.TwistedLeviMackeyTraceTransfer

/-! # The descent endomorphisms on the proper induction span -/

noncomputable section

set_option maxHeartbeats 1200000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis MeasureTheory

universe u v z w

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [Algebra F E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [IsModuleTopology F E]
  {n : ℕ} (σ : E ≃ₐ[F] E) {B : BlockShape n}
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
  (C : ProperRefinement E B)
  [MeasurableSpace (C.1.Levi E)] [BorelSpace (C.1.Levi E)] [T2Space (C.1.Levi E)]
  [LocallyCompactSpace (C.1.Levi E)] [TotallyDisconnectedSpace (C.1.Levi E)]
  (ν : Measure (C.1.Levi E)) [ν.IsHaarMeasure]
  {CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.1.Levi E)}
  {L : SchwartzBruhat (C.1.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)}
  (hCT : IsLeviInductionTransfer.{u, v, z} σ B μ C.1 ν CT)
  (hL : IsLeviJacquetTransfer.{u, v, z} σ C.2.1 μ ν L)

include hCT hL

/-- Descent of a finite-length twisted trace lies in the piece for the chosen refinement. -/
theorem twistedDistribution_comp_mem_inducedTraceSpan
    {X : Type w} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ (B.Levi E) X) (hρ : IsAdmissible ρ)
    (hρlen : (SmoothRep.of ρ hρ.1).HasFiniteLength)
    (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)) :
    twistedDistribution μ ρ hρ A.toLinearMap ∘ₗ (L ∘ₗ CT) ∈
      Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C) := by
  let J : Representation ℂ (C.1.Levi E) (RelJacquetModule C.1 ρ) := relJacquet C.2.1 ρ
  let AJ : J.Equiv (J.comp (leviAut σ C.1).toMonoidHom) :=
    relJacquetSigmaIntertwiner σ C.2.1 A
  let I := Induction.smoothInduced (relParabolic E B C.1) (J.comp (relProjection E B C.1))
  let AI : I.Equiv (I.comp (leviAut σ B).toMonoidHom) :=
    relInducedSigmaIntertwiner σ B C.1 J AJ
  let P := Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C)
  obtain ⟨hJ, hJlen, hI, htr⟩ :=
    twistedDistribution_comp_leviTransfers.{u, v, z, w} σ μ ν C.2.1 hCT hL ρ hρ hρlen A
  change IsAdmissible J at hJ
  change (SmoothRep.of J hJ.1).HasFiniteLength at hJlen
  change IsAdmissible I at hI
  change _ = twistedDistribution μ I hI AI.toLinearMap at htr
  have hmem : twistedDistribution μ I hI AI.toLinearMap ∈ P :=
    relInduced_twistedDistribution_mem_span.{u, v, z, w} σ μ C ν hCT J hJ hJlen AJ hI
  exact Eq.mpr (congrArg (fun d : Distribution (B.Levi E) => d ∈ P) htr) hmem

variable [CharZero E]

private theorem relInduced_comp_mem_inducedTraceSpan
    {D : BlockShape n} (hDB : D.parabolic E ≤ B.parabolic E)
    {X : Type z} [AddCommGroup X] [Module ℂ X]
    (Ξ : Representation ℂ (D.Levi E) X) (hΞ : IsAdmissible Ξ) (hΞirr : Ξ.IsIrreducible)
    (A : Ξ.Equiv (Ξ.comp (leviAut σ D).toMonoidHom))
    (hI : IsAdmissible (Induction.smoothInduced (relParabolic E B D)
      (Ξ.comp (relProjection E B D)))) :
    twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B D Ξ A).toLinearMap ∘ₗ (L ∘ₗ CT) ∈
      Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C) := by
  let Y : Type (max v z) :=
    Induction.SmoothFunctions (relParabolic E B D) (Ξ.comp (relProjection E B D))
  let I : Representation ℂ (B.Levi E) Y :=
    Induction.smoothInduced (relParabolic E B D) (Ξ.comp (relProjection E B D))
  let AI : I.Equiv (I.comp (leviAut σ B).toMonoidHom) :=
    relInducedSigmaIntertwiner σ B D Ξ A
  have hΞlen : (SmoothRep.of Ξ hΞ.1).HasFiniteLength :=
    SmoothRep.hasFiniteLength_of_isIrreducible (A := SmoothRep.of Ξ hΞ.1) hΞirr
  have hIlen : (SmoothRep.of I hI.1).HasFiniteLength :=
    relInduced_finiteLength.{v, z} hDB Ξ hΞ.1 hΞlen
  exact twistedDistribution_comp_mem_inducedTraceSpan.{u, v, z, max v z} σ μ C ν hCT hL
    I hI hIlen AI

/-- The transfers send the whole proper induction span into the piece for the chosen
refinement. -/
theorem leviDescent_comp_mem_inducedTraceSpan
    {d : Distribution (B.Levi E)} (hd : d ∈ leviProperInducedSpan.{u, v, z} σ B μ) :
    d ∘ₗ (L ∘ₗ CT) ∈ Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C) := by
  let P := Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C)
  let T : Distribution (B.Levi E) →ₗ[ℂ] Distribution (B.Levi E) :=
    LinearMap.lcomp ℂ ℂ (L ∘ₗ CT)
  suffices h : leviProperInducedSpan.{u, v, z} σ B μ ≤ P.comap T from h hd
  apply Submodule.span_le.mpr
  rintro d ⟨D, hDB, _, X, iAdd, iMod, Ξ, hΞ, hΞirr, A, hI, hd'⟩
  exact Eq.mpr (congrArg (fun d : Distribution (B.Levi E) => T d ∈ P) hd')
    (relInduced_comp_mem_inducedTraceSpan.{u, v, z} σ μ C ν hCT hL hDB Ξ hΞ hΞirr A hI)

/-- Precomposition restricts to the proper induction span and has range in the piece for
the chosen refinement. -/
theorem exists_leviDescentEnd :
    let U := leviProperInducedSpan.{u, v, z} σ B μ
    ∃ T : Module.End ℂ U, ∀ d : U,
      (T d : Distribution (B.Levi E)) = (d : Distribution (B.Levi E)) ∘ₗ (L ∘ₗ CT) ∧
      T d ∈ leviInducedPiece.{u, v, z} σ B μ C := by
  let U := leviProperInducedSpan.{u, v, z} σ B μ
  let P := Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B μ C)
  let T : Distribution (B.Levi E) →ₗ[ℂ] Distribution (B.Levi E) :=
    LinearMap.lcomp ℂ ℂ (L ∘ₗ CT)
  have hPU : P ≤ U := Submodule.span_le.mpr fun _ hd =>
    Submodule.subset_span ⟨C.1, C.2.1, C.2.2, hd⟩
  have hT (d : U) : T d.1 ∈ P :=
    leviDescent_comp_mem_inducedTraceSpan.{u, v, z} σ μ C ν hCT hL d.2
  exact ⟨(T ∘ₗ U.subtype).codRestrict U (fun d => hPU (hT d)), fun d => ⟨rfl, hT d⟩⟩

end Langlands.BaseChange.TwistedLeviPaleyWiener
