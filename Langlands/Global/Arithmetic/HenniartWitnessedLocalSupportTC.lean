import Langlands.Automorphic.AssociatedFactorTCStatement
import Langlands.Automorphic.IsobaricLocalSupportInduction
import Langlands.Global.Arithmetic.HenniartWitnessedGenerator
import Langlands.Global.Factors.HenniartCompositeMapStatement

/-!
# Attached local support of witnessed generators over totally complex fields

For a weakly associated pair, the totally complex form of Henniart (2000),
Théorème 2.4, supplies normalized induction factors. The same factors define the
automorphic element of a `WitnessedGenerator` and the attached supercuspidal
support of the cuspidal class after transport from the completion. The Weil
element of the generator realizes the exact class of the local restriction.
-/

noncomputable section

set_option autoImplicit false

universe uK uW uP uV

namespace Langlands.VirtualRepresentation.RelativeGlobal

open Langlands.Global Langlands.Global.CompletionPadic Langlands.ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality Langlands.Automorphic Langlands.Correspondence
open Langlands.VirtualRepresentation.PadicSupercuspidal

variable {F E : Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [CompactSpace (AdeleQuotient F)]
  {c : FundamentalClass.ClassFamily.{0}}

omit [NumberField.IsTotallyComplex F] [CompactSpace (AdeleQuotient F)] in
private theorem includeUnitary_completionCarrier
    (v : FinitePlace F) (K : PadicField.{uK} (residuePrime v))
    (α : letI := (padicField v).algebra
      K.Carrier ≃ₐ[Padic (residuePrime v)] (padicField v).Carrier)
    (x : UnitaryLattice.{0, 0} (padicField v)) :
    includeUnitary K (carrierUnitaryLatticeEquiv.{uK, 0, uV} K
      (completionSupercuspidalLatticeEquiv v rfl K α x)) =
      carrierLatticeEquiv.{uK, 0, uV} K
        (latticeEquiv K (padicField v) α (includeUnitary (padicField v) x)) := by
  rw [includeUnitary_carrierUnitaryLatticeEquiv]
  let := (padicField v).algebra
  let β : K.Carrier ≃ₐ[Padic (residuePrime v)] (padicField v).Carrier := α
  exact congrArg (carrierLatticeEquiv.{uK, 0, uV} K)
    (includeUnitary_unitaryLatticeEquiv K (padicField v) β x)

/-- Realize the local restriction of a weakly associated unitary Weil representation
by a witnessed generator. Its actual induction factors give the attached local
supercuspidal support of the same cuspidal class at the identified completion. -/
theorem exists_witnessedGenerator_localSupportTC
    (hcalip : CuspidalAllLocalIrreduciblePresentationExistenceStatement.{0, uP})
    (hacc : RelativeWeilGroup.AssociatedCentralCharacterStatement.{0, uW, uP})
    (hasi : RelativeWeilGroup.AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP})
    (hc : RelativeWeilGroup.IsArithmeticClassFamily c) (v : FinitePlace F)
    (S : FiniteRepresentation.{0, 0, uW} ℂ (RelativeWeilGroup c F E))
    (hirr : S.IsIrreducible) (hu : S.IsUnitary) {r : ℕ}
    (π : CuspidalOperatorRealization.IsoClass F r)
    (hπ : RelativeWeilGroup.IsWeaklyAssociatedClass.{0, uW, uP} S π)
    (w : FinitePlacesAbove E v)
    (rec : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v w.1))
    (ι : Weil.Local.localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F E)
    (hι : RelativeWeilGroup.IsLocalRelativeWeilMap v w.1 rec ι)
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (hp : residuePrime v = p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier) :
    letI := K.canonicalTopologicalData.topology
    ∃ (hS : S.IsContinuous) (d : WitnessedGenerator.{0, uW, uP} F E c v)
      (ρ : SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (r + 1) K.Carrier))
      (s : Multiset (Σ k : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat)),
      π.HasPadicLocalComponent.{0, uP, uK, max uK uV} v hp K α ρ ∧
      K.canonicalTopologicalData.IsSupercuspidalSupport ρ
        (s.map (supercuspidalSupportDatum K)) ∧
      LocalWeil.realizeExact (padicField v)
          (LocalWeil.includeUnitary (padicField v) d.weilElement) =
        localExactClass F E c v S hS ι ∧
      IsobaricData.localSupportLattice K s =
        includeUnitary K (carrierUnitaryLatticeEquiv.{uK, 0, uV} K
          (completionSupercuspidalLatticeEquiv v hp K α d.automorphicElement)) := by
  subst p
  obtain ⟨T, rfl⟩ := π.exists_representative
  obtain ⟨P₀, -⟩ := (RelativeWeilGroup.isWeaklyAssociatedClass_isoClass_iff S T).mp hπ
  obtain ⟨Q, hQ⟩ := hcalip F r T P₀
  have hassoc := isWeaklyAssociated_of_isWeaklyAssociatedClass S T hπ Q.universeLift.{uP}
  have hlirr :=
    (CuspidalSpectralPresentation.universeLift_localComponent_isIrreducible_iff.{uP, 0, 0} Q v).mpr
      (hQ v).1
  have hladm :=
    (CuspidalSpectralPresentation.universeLift_localComponent_isAdmissible_iff.{uP, 0, 0} Q v).mpr
      (hQ v).2
  have hcent := RelativeWeilGroup.hasUnitaryCentralCharacter_of_associatedCentralCharacter
    F E c hacc hc S T hπ hu
  obtain ⟨B, σ, hσ, ⟨e⟩⟩ := hasi c hc F E S T hirr hu hcent hπ _ v hlirr hladm
  let d := WitnessedGenerator.ofUnitaryInduction F E c v S hirr hu T _ hassoc w rec ι hι
    hlirr hladm B σ hσ e
  obtain ⟨ρ, s, hρ, hs, hL⟩ :=
    IsobaricData.exists_localSupport_of_normalizedInduction.{0, uP, uK, 0, uV}
      K rfl α T (Q.universeLift.{uP}) hlirr B σ hσ e
  let x := (padicField v).canonicalTopologicalData.unitaryInductionSupport B σ hσ
  have hd : d.automorphicElement = x := rfl
  have hx := (includeUnitary_completionCarrier.{uK, uV} v K α x).symm
  have hS := localUnitaryExpansion_spec F E c v S hassoc.1 hu ι
  refine ⟨hassoc.1, d, ρ, s, hρ, hs, hS, ?_⟩
  exact hL.trans (hx.trans (congrArg (fun y => includeUnitary K
    (carrierUnitaryLatticeEquiv.{uK, 0, uV} K
      (completionSupercuspidalLatticeEquiv v rfl K α y))) hd.symm))

end Langlands.VirtualRepresentation.RelativeGlobal
