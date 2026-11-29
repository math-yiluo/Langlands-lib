import Langlands.BaseChange.TwistedLeviInductionFiniteLength
import Langlands.BaseChange.TwistedCharacter.Devissage
import Langlands.Representation.Smooth.SmallRealizationProof

/-! # Twisted relative inductions belong to the irreducible twisted spectrum span -/

noncomputable section

open scoped MonoidAlgebra

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear MeasureTheory Induction TopologicalSpace

universe u v z

/-- Admissibility and finite length of relative induction give the span assertion
by twisted trace dévissage. -/
theorem twistedLeviInducedSpan : TwistedLeviInducedSpanStatement.{u,v,z} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  let := hE.1
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let : ∀ D : BlockShape n, MeasurableSpace (D.Levi E) := fun _ => borel _
  let : ∀ D : BlockShape n, BorelSpace (D.Levi E) := fun _ => ⟨rfl⟩
  let : ∀ D : BlockShape n, T2Space (D.Levi E) := levi_t2Space_of_finite F E
  let : ∀ D : BlockShape n, LocallyCompactSpace (D.Levi E) :=
    levi_locallyCompactSpace_of_finite F E
  let : ∀ D : BlockShape n, TotallyDisconnectedSpace (D.Levi E) :=
    levi_totallyDisconnectedSpace_of_finite F E
  intro B C hCB μ _ X _ _ Ξ hΞ hIrr A
  let : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) E) :=
    fun i => LocalFieldTopology.generalLinear_secondCountableTopology E (B.size i)
  let : SecondCountableTopology (B.Levi E) := inferInstance
  let : IsSimpleModule ℂ[C.Levi E] Ξ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule Ξ).mp hIrr
  have hLen : IsFiniteLength ℂ[C.Levi E] Ξ.asModule :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hI := relInduced_isAdmissible hCB Ξ hΞ
  refine ⟨hI, ?_⟩
  let θ := leviAut σ B
  apply twistedDistribution_mem_of_finiteLength μ θ _
    (SmoothRep.of _ hI.1) hI (relInduced_finiteLength hCB Ξ hΞ.1 hLen)
    (relInducedSigmaIntertwiner σ B C Ξ A)
  intro D hD hIrrD _ AD
  obtain ⟨R, hIrrR, ⟨e⟩⟩ := exists_irreducible_smoothRep_equiv_of_separable.{v,max v z,z}
    D hIrrD
  let AR : R.representation.Equiv (R.representation.comp θ.toMonoidHom) :=
    (e.symm.trans AD).trans
      (Representation.Equiv.mk e.toLinearEquiv (fun g => e.isIntertwining' (θ g)))
  have hR := isAdmissible_of_equiv e hD
  have he := twistedDistribution_eq_of_equivariant μ _ hD _ hR AD.toLinearMap AR.toLinearMap
    e.toLinearEquiv (fun g x => e.toIntertwiningMap.isIntertwining _ _ g x) (by
      intro x
      change e (AD x) = e (AD (e.symm (e x)))
      rw [e.symm_apply_apply])
  rw [he]
  exact Submodule.subset_span (twistedDistribution_mem_twistedSpectrum μ θ hR hIrrR AR)

end Langlands.BaseChange.TwistedLeviPaleyWiener
