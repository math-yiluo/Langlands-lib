import Langlands.Automorphic.Unramified.CertifiedStrongBaseChangeSupportReductionStatement
import Langlands.Automorphic.Unramified.CyclicWeakBaseChangeComplexPlaceComparisons
import Langlands.Automorphic.Unramified.UniquePlaceCyclicPrimeStep
import Langlands.Automorphic.PadicLocalComponentSupport

/-! # B5 from strong cyclic base change, given the certified local base change -/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

open scoped NumberField

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality

variable {A : Type*} [Field A] [NumberField A]

local instance supercuspidalReductionRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions A n) := Submodule.addCommGroup _
local instance supercuspidalReductionContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions A n) := Submodule.addCommGroup _
local instance supercuspidalReductionSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions A n) := Submodule.addCommGroup _
local instance supercuspidalReductionFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms A n) := Submodule.addCommGroup _
local instance supercuspidalReductionLocalAddCommGroup {n : ℕ} {v : FinitePlace A}
    (L : LocalRealization A n v) : AddCommGroup L.Space := Submodule.addCommGroup _

/-- `CertifiedLocalCyclicBaseChangeStatement` (interface E2 in certified form) at the
universes of the local fields and local representations of the premise gives the reduction
of B5 to strong cyclic base change on support. -/
theorem cyclicWeakBaseChangeSupercuspidalCertifiedReduction :
    CyclicWeakBaseChangeSupercuspidalCertifiedReductionStatement.{uF, uE, uV, uW} := by
  classical
  intro hCert hStrong F E _ _ _ _ _ _ _ _ hprime v w hw r S T P hS hPsc hWeak
  obtain ⟨hN, -, -, -⟩ := hStrong
  let : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  let : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  let p := CompletionPadic.residuePrime v
  let K := CompletionPadic.padicField v
  let T₀ := K.canonicalTopologicalData
  let := K.algebra
  let := T₀.topology
  let Sv := uniquePlaceCyclicPrimeStep w hw hprime
  obtain ⟨Ch, hW, hσ⟩ := hCert p Sv
  -- The singletons of `S` and `T` are unitary and related by weak base change.
  let DF := IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass)
  let DE := IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank T.isoClass)
  have hDF : DF.IsUnitary :=
    IsobaricData.isUnitary_ofCuspidal.mpr (S.isUnitarizable_of_hasUnitaryCentralCharacter hS)
  have hDE : DE.IsUnitary := IsobaricData.isUnitary_ofCuspidal.mpr
    (T.isUnitarizable_of_hasUnitaryCentralCharacter
      (hasUnitaryCentralCharacter_of_isWeakBaseChangeOf.{uF, uE, uV, uW} S T hS hWeak))
  have hDEF : IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW} DE DF :=
    (IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff.{uF, uE, uV, uW}
      T.isoClass S.isoClass).mpr hWeak
  -- A presentation of `S` irreducible and admissible at every finite place.
  obtain ⟨P₀, -, -⟩ :=
    (CuspidalOperatorRealization.IsoClass.isWeakBaseChangeOf_isoClass_iff.{uF, uE, uV, uW}
      T S).mp hWeak
  obtain ⟨Q, s₀, hQ, hs₀, hSupportF⟩ :=
    IsobaricData.exists_hasLocalSupercuspidalSupport_ofCuspidal.{uF, uV, uV, uE} S P₀ v
  let π₀ : SmoothRep.{0, uF, uF} ℂ (GeneralLinear (r + 1) K.Carrier) :=
    SmoothRep.of (Q.localComponent v).representation (Q.localComponent v).isSmooth_canonical
  let eπ := π₀.universeLiftEquiv.{uE}
  let αF : Sv.base.Carrier ≃ₐ[Padic p]
      (CompletionPadic.padicFieldAt v (rfl : CompletionPadic.residuePrime v = p)).Carrier :=
    AlgEquiv.refl
  let sF := s₀.map (Correspondence.supercuspidalSupportLabel K)
  -- Clause N′ gives the support upstairs.
  have hpE : CompletionPadic.residuePrime w.1 = p := residuePrime_eq_of_liesOver v w.1
  have hUp := hN p Sv Ch hσ F E (uniquePlaceCyclicPrimeStep_degree w hw hprime) DF DE hDF hDE
    hDEF v w hw rfl hpE αF (uniquePlaceCyclicPrimeStepTopEquiv w hw hprime)
    (uniquePlaceCyclicPrimeStepTopEquiv_embedding w hw hprime) sF hSupportF
  obtain ⟨ρ, hAttachE, hρS⟩ := IsobaricData.HasLocalSupercuspidalSupport.exists_ofCuspidal hUp
  let := Sv.top.canonicalTopologicalData.topology
  have hρI : ρ.IsIrreducible := hρS.isIrreducible
  have hρsc := CuspidalOperatorRealization.IsoClass.isSupercuspidal_of_hasPadicLocalComponent
    T P w.1 hPsc hpE Sv.top _ ρ hρI hAttachE
  have hcard := Sv.top.canonicalTopologicalData.card_eq_one_of_isSupercuspidalSupport_of_isSupercuspidal
    (Nat.succ_pos r) hρI hρsc hρS
  rw [Multiset.card_map] at hcard
  have hsum : (sF.map fun x => Multiset.card (Ch x.1 x.2)).sum = 1 :=
    (Multiset.card_bind _ _).symm.trans hcard
  -- Every local base change is nonempty, by the rank clause (W1).
  have hne : ∀ x ∈ sF, 1 ≤ Multiset.card (Ch x.1 x.2) := by
    intro x _
    have hrank := ((hW x.1).1 x.2).1
    refine Multiset.card_pos.mpr fun h0 => ?_
    rw [h0] at hrank
    simp at hrank
  have hle : Multiset.card sF ≤ (sF.map fun x => Multiset.card (Ch x.1 x.2)).sum := by
    calc Multiset.card sF = (sF.map fun _ => (1 : ℕ)).sum := by simp
      _ ≤ _ := Multiset.sum_map_le_sum_map _ _ hne
  have hsF0 : sF ≠ 0 := by
    rintro h0
    rw [h0] at hsum
    simp at hsum
  have hsF : Multiset.card sF = 1 := by
    have := Multiset.card_pos.mpr hsF0
    omega
  have hs₀card : Multiset.card s₀ = 1 := by simpa [sF] using hsF
  obtain ⟨d, hd⟩ := Multiset.card_eq_one.mp hs₀card
  rw [hd] at hs₀
  have hπsc := T₀.isSupercuspidal_of_isSupercuspidalSupport_singleton hs₀
  have hπ₀sc : GeneralLinear.IsSupercuspidal π₀.representation :=
    GeneralLinear.isSupercuspidal_of_equiv eπ.symm hπsc
  exact ⟨S, Q, rfl, LocalRealization.isSupercuspidal_of_canonical _ (hQ v).1 hπ₀sc⟩

/-- The totally complex form, by forgetting the extra instance. -/
theorem cyclicWeakBaseChangeSupercuspidalCertifiedReductionTC :
    CyclicWeakBaseChangeSupercuspidalCertifiedReductionTCStatement.{uF, uE, uV, uW} := by
  intro hCert hStrong F E _ _ _ _ _ _ _ _ _
  exact cyclicWeakBaseChangeSupercuspidalCertifiedReduction.{uF, uE, uV, uW}
    hCert hStrong F E

end Langlands.Automorphic.Unramified
