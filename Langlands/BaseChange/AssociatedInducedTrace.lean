import Langlands.AllField.Representation.Classification.IrreducibleProductFiniteLengthProof
import Langlands.BaseChange.AssociatedInducedRegularValue
import Langlands.BaseChange.TwistedRegularTraceComparison

/-! # Twisted distributions of associated inductions on one GL -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear CuspidalSupport MeasureTheory

universe u v z

/-- Normalized induction of irreducible σ-pairs and normalized induction of
their Weyl transports give the same twisted distribution. -/
theorem associatedInducedTwistedDistribution_eq
    (hDensity : TwistedCharacterLocalIntegrabilityStatement.{u,v,max v z})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (l n : ℕ) (hE : IsCyclicAlgebra σ l) (hn : 0 < n)
    {B C : BlockShape n} {w : Equiv.Perm (Fin n)} (hw : ConjugatesLevi (F := E) B C w)
    {W : Fin B.length → Type z} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (P : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (W i))
    (hP : ∀ i, IsAdmissible (P i)) (hPir : ∀ i, (P i).IsIrreducible)
    (A : ∀ i, SigmaIntertwiner σ (B.size i) (P i)) :
    haveI := LocalFieldTopology.generalLinear_t2Space E n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    let Q := associatedBlockRepresentation hw P
    let hQ : ∀ i, IsAdmissible (Q i) := fun i =>
      isAdmissible_comp_continuousMulEquiv _ (associatedBlockReindex hw i) (hP _)
    let A' := associatedBlockSigmaIntertwiner hw σ P A
    let I := (LocalFieldData.ofInstances E).normalizedProductInduced B P
    let J := (LocalFieldData.ofInstances E).normalizedProductInduced C Q
    ∀ (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure],
      twistedDistribution μ I (isAdmissible_normalizedProductInduced B P hP)
          (inducedSigmaIntertwiner σ B A).toLinearMap =
        twistedDistribution μ J (isAdmissible_normalizedProductInduced C Q hQ)
          (inducedSigmaIntertwiner σ C A').toLinearMap := by
  let _ := LocalFieldTopology.generalLinear_t2Space E n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace E n
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  let _ : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro Q hQ A' I J μ hμ
  let T := LocalFieldData.ofInstances E
  have hQir : ∀ i, (Q i).IsIrreducible := fun i =>
    (isIrreducible_comp_continuousMulEquiv_iff _ (associatedBlockReindex hw i)).mpr (hPir _)
  have hIlen : IsFiniteLength (MonoidAlgebra ℂ (GeneralLinear n E)) I.asModule :=
    AllField.Classification.irreducibleProductFiniteLength E T n hn B
      (fun i => SmoothRep.of (P i) (hP i).1) hPir
  have hJlen : IsFiniteLength (MonoidAlgebra ℂ (GeneralLinear n E)) J.asModule :=
    AllField.Classification.irreducibleProductFiniteLength E T n hn C
      (fun i => SmoothRep.of (Q i) (hQ i).1) hQir
  refine twistedDistribution_eq_of_sigmaRegularValues hDensity F E σ l n hE
    I (isAdmissible_normalizedProductInduced B P hP) hIlen (inducedSigmaIntertwiner σ B A)
    J (isAdmissible_normalizedProductInduced C Q hQ) hJlen (inducedSigmaIntertwiner σ C A') μ ?_
  intro x hx
  obtain ⟨c, h₁, h₂⟩ := exists_associatedInducedRegularValue F E σ l n hE hn hw P hP hPir A x hx
  exact ⟨c, h₁ μ, h₂ μ⟩

end Langlands.BaseChange
