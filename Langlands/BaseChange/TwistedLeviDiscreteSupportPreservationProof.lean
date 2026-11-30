import Langlands.BaseChange.RelativeCuspidalEmbedding
import Langlands.BaseChange.RelativeInductionJacquetSupport
import Langlands.BaseChange.TwistedLeviDiscreteSupportPreservationStatement
import Langlands.BaseChange.TwistedLeviInductionFiniteLength
import Langlands.BaseChange.TwistedLeviJacquetDescentAssembly
import Langlands.Representation.Smooth.SmallRealizationProof

/-! # Preservation of discrete support under relative Jacquet restriction and induction -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open CuspidalSupport GeneralLinear HarmonicAnalysis MeasureTheory PadicField.TopologicalData
open WeylBranchPieces (IsSubquotient)

universe u v z

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2000000 in
private theorem preservation_padic {F : Type u} [Field F] [TopologicalSpace F] [CharZero F]
    {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} [Algebra F E.Carrier] (T : E.TopologicalData)
    (hModule : letI := T.topology; IsModuleTopology F E.Carrier)
    (σ : E.Carrier ≃ₐ[F] E.Carrier) {n : ℕ} (B C : BlockShape n)
    (hCB : C.parabolic E.Carrier ≤ B.parabolic E.Carrier) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := T.leviTopologicalGroup C
    letI := hModule
    ∀ [MeasurableSpace (B.Levi E.Carrier)] [BorelSpace (B.Levi E.Carrier)]
      [T2Space (B.Levi E.Carrier)] [LocallyCompactSpace (B.Levi E.Carrier)]
      [TotallyDisconnectedSpace (B.Levi E.Carrier)]
      [MeasurableSpace (C.Levi E.Carrier)] [BorelSpace (C.Levi E.Carrier)]
      [T2Space (C.Levi E.Carrier)] [LocallyCompactSpace (C.Levi E.Carrier)]
      [TotallyDisconnectedSpace (C.Levi E.Carrier)]
      (μ : Measure (B.Levi E.Carrier)) [μ.IsHaarMeasure]
      (ν : Measure (C.Levi E.Carrier)) [ν.IsHaarMeasure]
      (CT : SchwartzBruhat (B.Levi E.Carrier) →ₗ[ℂ] SchwartzBruhat (C.Levi E.Carrier))
      (L : SchwartzBruhat (C.Levi E.Carrier) →ₗ[ℂ] SchwartzBruhat (B.Levi E.Carrier)),
      IsLeviInductionTransfer.{u,v,z} σ B μ C ν CT →
      IsLeviJacquetTransfer.{u,v,z} σ hCB μ ν L →
      ∀ x ∈ leviDiscreteSupportSpan.{u,v,z} σ B μ,
        x ∘ₗ (L ∘ₗ CT) ∈ leviDiscreteSupportSpan.{u,v,z} σ B μ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := T.leviTopologicalGroup C
  let := hModule
  let : CharZero E.Carrier := charZero_of_injective_algebraMap (algebraMap F E.Carrier).injective
  intro _ _ _ _ _ _ _ _ _ _ μ _ ν _ CT L hCT hL
  let : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) E.Carrier) :=
    fun i => LocalFieldTopology.generalLinear_secondCountableTopology E.Carrier (B.size i)
  let : SecondCountableTopology (B.Levi E.Carrier) := inferInstance
  let θ := leviAut σ B
  let S := leviDiscreteSupportSpan.{u,v,z} σ B μ
  let pull : Distribution (B.Levi E.Carrier) →ₗ[ℂ] Distribution (B.Levi E.Carrier) :=
    LinearMap.lcomp ℂ ℂ (L ∘ₗ CT)
  have hPreserve : S ≤ S.comap pull := by
    apply Submodule.span_le.mpr
    rintro _ ⟨W, _, _, π, hπ, A, hπi, hSupport, rfl⟩
    let J := relJacquet hCB π
    let AJ := relJacquetSigmaIntertwiner σ hCB A
    let I := Induction.smoothInduced (relParabolic E.Carrier B C)
      (J.comp (relProjection E.Carrier B C))
    have hLen := SmoothRep.hasFiniteLength_of_isIrreducible (A := SmoothRep.of π hπ.1) hπi
    obtain ⟨hJ, hJlen, hJacquet⟩ := twistedDistribution_comp_eq_of_leviJacquetTransfer
      σ hCB μ ν hL π hπ hLen A
    have hI : IsAdmissible I := relInduced_isAdmissible hCB J hJ
    have hIlen : (SmoothRep.of I hI.1).HasFiniteLength :=
      relInduced_finiteLength hCB J hJ.1 hJlen
    change twistedDistribution μ π hπ A.toLinearMap ∘ₗ (L ∘ₗ CT) ∈ S
    rw [← LinearMap.comp_assoc, hJacquet, hCT _ J hJ AJ hI]
    apply twistedDistribution_mem_of_finiteLength.{v,max v z} μ θ S (SmoothRep.of I hI.1) hI
      hIlen (relInducedSigmaIntertwiner σ B C J AJ)
    intro D hD hDi hDI AD
    obtain ⟨R, hRi, ⟨e⟩⟩ := exists_irreducible_smoothRep_equiv_of_separable.{v,max v z,z} D hDi
    let AR : R.representation.Equiv (R.representation.comp θ.toMonoidHom) :=
      (e.symm.trans AD).trans
        (Representation.Equiv.mk e.toLinearEquiv (fun g => e.isIntertwining' (θ g)))
    have hR := isAdmissible_of_equiv e hD
    have hRI : IsSubquotient I R.representation :=
      (SmoothRep.isSubquotient_iff_representation.mp hDI).of_equiv_right e
    have hTrace := twistedDistribution_eq_of_equivariant μ _ hD _ hR AD.toLinearMap AR.toLinearMap
      e.toLinearEquiv (fun g x => e.toIntertwiningMap.isIntertwining _ _ g x) (by
        intro x
        change e (AD x) = e (AD (e.symm (e x)))
        rw [e.symm_apply_apply])
    rw [hTrace]
    refine twistedDistribution_mem_twistedSpectrumSpan μ θ _ hR hRi ?_ AR
    have commonSupport (Q : BlockShape n) (hQ : Q.parabolic E.Carrier ≤ B.parabolic E.Carrier)
        {V : Type z} [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ (B.Levi E.Carrier) V) (hρ : IsLeviSigmaDiscrete σ B μ ρ)
        {X : Type z} [AddCommGroup X] [Module ℂ X]
        (ξ : Representation ℂ (Q.Levi E.Carrier) X) (hξi : ξ.IsIrreducible)
        (hξc : IsLeviCuspidal Q ξ) :
        let P := Induction.smoothInduced (relParabolic E.Carrier B Q)
          (ξ.comp (relProjection E.Carrier B Q))
        IsSubquotient P π → IsSubquotient P ρ → HasLeviSigmaDiscreteSupport σ B μ R.representation := by
      intro P hπP hρP
      have hRP := relativeInductionJacquet_constituentSupport.{v,z,z,z} T B Q C hQ hCB
        X ξ hξi hξc W π hπ.1 hπi R R.representation hR.1 hRi hπP hRI
      exact Or.inr ⟨Q, hQ, V, inferInstance, inferInstance, ρ, hρ, X, inferInstance,
        inferInstance, ξ, hξi, hξc, hRP, hρP⟩
    rcases hSupport with hDisc | ⟨Q, hQ, V, _, _, ρ, hρ, X, _, _, ξ, hξi, hξc, hπP, hρP⟩
    · obtain ⟨Q, hQ, X, _, _, ξ, hξi, hξc, hπP⟩ := relativeCuspidalEmbedding.{v,z} T B W π hπ.1 hπi
      exact commonSupport Q hQ π hDisc ξ hξi hξc hπP hπP
    · exact commonSupport Q hQ ρ hρ ξ hξi hξc hπP hρP
  exact fun _ hx => hPreserve hx

set_option maxHeartbeats 2000000 in
/-- The transpose of relative Jacquet transfer followed by induction transfer
preserves the span of twisted traces with discrete support. -/
theorem twistedLeviDiscreteSupportPreservation :
    TwistedLeviDiscreteSupportPreservationStatement.{u,v,z} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  let : Module.Finite F E := hE.1
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let : ∀ D : BlockShape n, MeasurableSpace (D.Levi E) := fun _ => borel _
  let : ∀ D : BlockShape n, BorelSpace (D.Levi E) := fun _ => ⟨rfl⟩
  let : ∀ D : BlockShape n, T2Space (D.Levi E) := levi_t2Space_of_finite F E
  let : ∀ D : BlockShape n, LocallyCompactSpace (D.Levi E) := levi_locallyCompactSpace_of_finite F E
  let : ∀ D : BlockShape n, TotallyDisconnectedSpace (D.Levi E) :=
    levi_totallyDisconnectedSpace_of_finite F E
  intro B C hCB μ _ ν _ CT L hCT hL
  let T := CharZeroLocalField.topologicalData E
  let extensionAlgebra : Algebra F (CharZeroLocalField.padicField E).Carrier := ‹Algebra F E›
  exact @preservation_padic.{u,v,z} F _ _ _ (CharZeroLocalField.residueChar E) _
    (CharZeroLocalField.padicField E) extensionAlgebra T (inferInstanceAs (IsModuleTopology F E))
    σ n B C hCB
    (inferInstanceAs (MeasurableSpace (B.Levi E))) (inferInstanceAs (BorelSpace (B.Levi E)))
    (inferInstanceAs (T2Space (B.Levi E))) (inferInstanceAs (LocallyCompactSpace (B.Levi E)))
    (inferInstanceAs (TotallyDisconnectedSpace (B.Levi E)))
    (inferInstanceAs (MeasurableSpace (C.Levi E))) (inferInstanceAs (BorelSpace (C.Levi E)))
    (inferInstanceAs (T2Space (C.Levi E))) (inferInstanceAs (LocallyCompactSpace (C.Levi E)))
    (inferInstanceAs (TotallyDisconnectedSpace (C.Levi E))) μ (inferInstanceAs μ.IsHaarMeasure)
    ν (inferInstanceAs ν.IsHaarMeasure) CT L hCT hL

end Langlands.BaseChange.TwistedLeviPaleyWiener
