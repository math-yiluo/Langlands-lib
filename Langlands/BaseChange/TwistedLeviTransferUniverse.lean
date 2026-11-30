import Langlands.BaseChange.TwistedLeviJacquetTensor
import Langlands.BaseChange.TwistedLeviJacquetTraceRealizationStatement
import Langlands.BaseChange.TwistedCharacter.InducedTraceTransport
import Langlands.Representation.Derivative.DerivativeEquivTransport
import Langlands.Representation.Smooth.AdmissibleSmallRealization

/-! # Carrier universes of the relative twisted trace transfers -/

noncomputable section

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis MeasureTheory

universe u v z w

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E] {n : ℕ} (σ : E ≃ₐ[F] E) {B C : BlockShape n}
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  [MeasurableSpace (C.Levi E)] [BorelSpace (C.Levi E)] [T2Space (C.Levi E)]
  [LocallyCompactSpace (C.Levi E)] [TotallyDisconnectedSpace (C.Levi E)]
  (μ : Measure (B.Levi E)) [μ.IsHaarMeasure] (ν : Measure (C.Levi E)) [ν.IsHaarMeasure]

omit [TopologicalSpace F] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] in
private theorem leviIntertwinerTransport_comm {A₀ : BlockShape n}
    {V : Type z} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (A₀.Levi E) V} {ρ : Representation ℂ (A₀.Levi E) W}
    (e : π.Equiv ρ) (A : π.Equiv (π.comp (leviAut σ A₀).toMonoidHom)) (x : V) :
    e (A x) = leviIntertwinerTransport σ A₀ A e (e x) := by
  change e (A x) = e (A (e.symm (e x)))
  rw [e.symm_apply_apply]

omit [TopologicalSpace F] [IsModuleTopology F E] in
/-- A Jacquet test map working at one carrier universe works at any carrier universe. -/
theorem isLeviJacquetTransfer_of_firstCountable [NonarchimedeanGroup (B.Levi E)]
    [FirstCountableTopology (B.Levi E)] (hCB : C.parabolic E ≤ B.parabolic E)
    (L : SchwartzBruhat (C.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E))
    (hL : IsLeviJacquetTransfer.{u, v, z} σ hCB μ ν L) :
    IsLeviJacquetTransfer.{u, v, w} σ hCB μ ν L := by
  intro f V _ _ ρ hρ hfin A
  obtain ⟨Y, hY, ⟨e⟩⟩ :=
    exists_admissible_smoothRep_equiv_of_firstCountable.{v, w, z} ρ hρ
  let A' := leviIntertwinerTransport σ B A e
  have hfin' : (SmoothRep.of Y.representation hY.1).HasFiniteLength :=
    Derivative.hasFiniteLength_of_equiv (A := SmoothRep.of ρ hρ.1)
      (B := SmoothRep.of Y.representation hY.1) e hfin
  obtain ⟨hJ', hJfin', htr⟩ := hL f Y Y.representation hY hfin' A'
  let eJ := relJacquetCongr hCB e
  have hJ := isAdmissible_of_equiv eJ.symm hJ'
  have hJfin : (SmoothRep.of (relJacquet hCB ρ) hJ.1).HasFiniteLength :=
    Derivative.hasFiniteLength_of_equiv (A := SmoothRep.of (relJacquet hCB Y.representation) hJ'.1)
      (B := SmoothRep.of (relJacquet hCB ρ) hJ.1) eJ.symm hJfin'
  refine ⟨hJ, hJfin, ?_⟩
  have hAmbient := twistedDistribution_eq_of_equivariant μ ρ hρ Y.representation hY
    A.toLinearMap A'.toLinearMap e.toLinearEquiv
    (fun g x => e.toIntertwiningMap.isIntertwining _ _ g x)
    (leviIntertwinerTransport_comm σ e A)
  have hJacquet := twistedDistribution_eq_of_equivariant ν _ hJ _ hJ'
    (relJacquetSigmaIntertwiner σ hCB A).toLinearMap
    (relJacquetSigmaIntertwiner σ hCB A').toLinearMap eJ.toLinearEquiv
    (fun g x => eJ.toIntertwiningMap.isIntertwining _ _ g x) (fun x => by
      obtain ⟨y, rfl⟩ := Jacquet.mk_surjective (ρ.comp (relParabolic E B C).subtype)
        (relProjection E B C).ker x
      change relJacquetMk C Y.representation (e (A y)) =
        relJacquetMk C Y.representation (A' (e y))
      rw [leviIntertwinerTransport_comm σ e A])
  rw [hAmbient, hJacquet]
  exact htr

/-- An induction test map working at one carrier universe works at any carrier universe. -/
theorem isLeviInductionTransfer_of_firstCountable [NonarchimedeanGroup (C.Levi E)]
    [FirstCountableTopology (C.Levi E)]
    (CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.Levi E))
    (hCT : IsLeviInductionTransfer.{u, v, z} σ B μ C ν CT) :
    IsLeviInductionTransfer.{u, v, w} σ B μ C ν CT := by
  intro V _ _ ρ hρ A hI
  obtain ⟨Y, hY, ⟨e⟩⟩ :=
    exists_admissible_smoothRep_equiv_of_firstCountable.{v, w, z} ρ hρ
  let A' := leviIntertwinerTransport σ C A e
  let eP : Representation.Equiv (ρ.comp (relProjection E B C))
      (Y.representation.comp (relProjection E B C)) :=
    Representation.Equiv.mk e.toLinearEquiv (fun q => e.isIntertwining' (relProjection E B C q))
  let eI := Induction.smoothInducedEquiv _ eP
  have hI' := isAdmissible_of_equiv eI hI
  have hFine := twistedDistribution_eq_of_equivariant ν ρ hρ Y.representation hY
    A.toLinearMap A'.toLinearMap e.toLinearEquiv
    (fun g x => e.toIntertwiningMap.isIntertwining _ _ g x)
    (leviIntertwinerTransport_comm σ e A)
  have hInduced := twistedDistribution_eq_of_equivariant μ _ hI _ hI'
    (relInducedSigmaIntertwiner σ B C ρ A).toLinearMap
    (relInducedSigmaIntertwiner σ B C Y.representation A').toLinearMap eI.toLinearEquiv
    (fun g x => eI.toIntertwiningMap.isIntertwining _ _ g x) (fun f => by
      apply Subtype.ext
      apply Subtype.ext
      funext g
      change Induction.eval _ _ (eI (relInducedSigmaIntertwiner σ B C ρ A f)) g =
        Induction.eval _ _ (relInducedSigmaIntertwiner σ B C Y.representation A' (eI f)) g
      simp only [eI, Induction.smoothInducedEquiv_eval, eval_relInducedSigmaIntertwiner]
      exact leviIntertwinerTransport_comm σ e A _)
  rw [hFine, hInduced]
  exact hCT Y Y.representation hY A' hI'

end Langlands.BaseChange.TwistedLeviPaleyWiener
