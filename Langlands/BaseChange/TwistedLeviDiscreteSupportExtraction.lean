import Langlands.BaseChange.TwistedLeviProperFactor
import Langlands.BaseChange.TwistedCharacter.DiscreteSupportExtraction
import Langlands.BaseChange.TwistedCharacter.InducedRealization

/-! # Discrete support in the factors of a twisted Levi representation -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open Classification GeneralLinear HarmonicAnalysis MeasureTheory TopologicalSpace
open PadicField.TopologicalData

universe u v z

section ProperSpan

variable {F : Type u} [CommRing F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
  {m : ℕ} (σ : E ≃ₐ[F] E)
  [T2Space (GeneralLinear m E)] [LocallyCompactSpace (GeneralLinear m E)]
  [TotallyDisconnectedSpace (GeneralLinear m E)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
  (ν : Measure (GeneralLinear m E)) [ν.IsHaarMeasure]

private theorem sigmaProperInducedSpan_lift_le :
    sigmaProperInducedSpan.{u,v,max v z} σ ν ≤ sigmaProperInducedSpan.{u,v,z} σ ν := by
  apply Submodule.span_le.mpr
  rintro d ⟨C, hC, X, _, _, Ξ, hΞ, hΞirr, A, hI, rfl⟩
  let : ∀ j : Fin C.length, SecondCountableTopology (GeneralLinear (C.size j) E) :=
    fun j => LocalFieldTopology.generalLinear_secondCountableTopology E (C.size j)
  let : SeparableSpace (C.Levi E) := inferInstanceAs (SeparableSpace (∀ j : Fin C.length,
    GeneralLinear (C.size j) E))
  exact twistedDistribution_mem_sigmaProperInducedSpan_of_separable.{u,v,z,max v z}
    σ ν C hC Ξ hΞ hΞirr A hI

end ProperSpan

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} [Algebra F E.Carrier]
  (T : E.TopologicalData) (hModule : letI := T.topology; IsModuleTopology F E.Carrier)
  (σ : E.Carrier ≃ₐ[F] E.Carrier) {n : ℕ} (B : BlockShape n)

set_option maxHeartbeats 1500000 in
/-- In any stable external factorization of a Levi pair outside the
proper-induction span, each factor support has an irreducible representative
with a σ-discrete invariant unramified twist. -/
theorem exists_block_sigmaDiscreteSeries_twist_of_not_mem_leviProperInducedSpan :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := hModule
    ∀ [MeasurableSpace (B.Levi E.Carrier)] [BorelSpace (B.Levi E.Carrier)]
      [T2Space (B.Levi E.Carrier)] [LocallyCompactSpace (B.Levi E.Carrier)]
      [TotallyDisconnectedSpace (B.Levi E.Carrier)]
      (μ : Measure (B.Levi E.Carrier)) [μ.IsHaarMeasure]
      {W : Type z} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (B.Levi E.Carrier) W)
      (hπ : IsAdmissible π) (_ : π.IsIrreducible)
      (A : π.Equiv (π.comp (leviAut σ B).toMonoidHom)),
      twistedDistribution μ π hπ A.toLinearMap ∉ leviProperInducedSpan.{u,v,z} σ B μ →
      ∀ (D : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E.Carrier)),
        (∀ i, (D i).IsAdmissible ∧ (D i).IsIrreducible ∧
          IsSigmaStable σ (B.size i) (D i).representation) →
        π.Equiv (FiniteTensor.external fun i => (D i).representation) →
        ∀ (s : Fin B.length → Multiset (CuspidalDatum.{max v z,v} T)),
          (∀ i, T.IsSupercuspidalSupport (D i).universeLift.{v} (s i)) →
          ∀ i, ∃ Q : SmoothRep.{0,v,max v z} ℂ (GeneralLinear (B.size i) E.Carrier),
            T.IsSupercuspidalSupport Q (s i) ∧
              ∃ χ : GeneralLinear (B.size i) E.Carrier →* ℂˣ,
                IsUnramifiedCharacter χ ∧ (∀ g, χ (entrywiseAut σ (B.size i) g) = χ g) ∧
                  IsSigmaDiscreteSeries σ (B.size i) (twist χ Q.representation) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := hModule
  intro _ _ _ _ _ μ _ W _ _ π hπ hπirr A hOutside D hD e s hs i
  classical
  let : ∀ m, T2Space (GeneralLinear m E.Carrier) :=
    LocalFieldTopology.generalLinear_t2Space E.Carrier
  let : ∀ m, LocallyCompactSpace (GeneralLinear m E.Carrier) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace E.Carrier
  let : ∀ m, TotallyDisconnectedSpace (GeneralLinear m E.Carrier) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier
  let : ∀ m, MeasurableSpace (GeneralLinear m E.Carrier) := fun _ => borel _
  let : ∀ m, BorelSpace (GeneralLinear m E.Carrier) := fun _ => ⟨rfl⟩
  let ν (j : Fin B.length) : Measure (GeneralLinear (B.size j) E.Carrier) := Measure.haar
  let : ∀ j, (ν j).IsHaarMeasure := fun _ => inferInstanceAs Measure.haar.IsHaarMeasure
  let ρ := fun j => (D j).representation
  let Ai (j : Fin B.length) : SigmaIntertwiner σ (B.size j) (ρ j) := (hD j).2.2.some
  let Aprod := leviTensorIntertwiner σ B Ai
  have hAdm := FiniteTensor.isAdmissible_external ρ (fun j => (hD j).1)
  have hIrr := (isIrreducible_iff_of_equiv e).mp hπirr
  obtain ⟨a, ha⟩ := exists_twistedDistribution_eq_smul_of_equiv μ (leviAut σ B)
    hAdm hIrr hπ e.symm Aprod A
  have hSmall : twistedDistribution (ν i) (ρ i) (hD i).1 (Ai i).toLinearMap ∉
      sigmaProperInducedSpan.{u,v,z} σ (ν i) := by
    intro hi
    rw [ha] at hOutside
    exact hOutside (Submodule.smul_mem _ a
      (twistedDistribution_external_mem_leviProperInducedSpan σ B μ ν ρ
        (fun j => (hD j).1) (fun j => (hD j).2.1) Ai i hi))
  let lifted := (D i).universeLift.{v}
  let eLift := (D i).universeLiftEquiv.{v}
  let ALift : SigmaIntertwiner σ (B.size i) lifted.representation :=
    eLift.symm.trans ((Ai i).trans (FiniteTensorFiltration.compCongr eLift _))
  have hLift := (SmoothRep.isAdmissible_universeLift_iff (D i)).mpr (hD i).1
  have hEq : twistedDistribution (ν i) (ρ i) (hD i).1 (Ai i).toLinearMap =
      twistedDistribution (ν i) lifted.representation hLift ALift.toLinearMap := by
    refine twistedDistribution_eq_of_equivariant (ν i) _ (hD i).1 _ hLift _ _
      eLift.toLinearEquiv (fun g w => eLift.toIntertwiningMap.isIntertwining _ _ g w) ?_
    intro w
    change eLift (Ai i w) = eLift (Ai i (eLift.symm (eLift w)))
    rw [eLift.symm_apply_apply]
  apply exists_sigmaDiscreteSeries_twist_of_not_mem_sigmaProperInducedSpan.{u,v,z}
    T hModule σ (B.positive i) (ν i) (s i) lifted hLift (hs i) ALift
  intro hi
  exact hSmall (hEq ▸ sigmaProperInducedSpan_lift_le.{u,v,z} σ (ν i) hi)

end Langlands.BaseChange.TwistedLeviPaleyWiener
