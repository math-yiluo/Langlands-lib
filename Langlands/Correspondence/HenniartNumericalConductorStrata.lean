import Langlands.Correspondence.HenniartNumericalReductionProof
import Langlands.HarmonicAnalysis.PadicUnitaryAdditiveCharacterExistsProof
import Langlands.Representation.Conductor.SupercuspidalPadicConductorExponentProof
import Langlands.Representation.Conductor.SupercuspidalPadicGenericConductor
import Langlands.Representation.RankinSelberg.SupercuspidalLFactorCharacterizationSupport
import Langlands.Representation.RankinSelberg.UnramifiedUnitaryPoleFreeProof
import Langlands.Weil.Representation.FilteredQuotientClassTransport

/-! # Finite conductors and conductor strata for numerical injections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Henniart.Numerical

open Correspondence VirtualRepresentation HarmonicAnalysis

universe uK uW uV

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) {k : ℕ}

/-- The first fixed level of a supercuspidal class over a p-adic field is finite. -/
theorem exists_supercuspidalConductor
    (π : SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat) :
    ∃ a : ℕ, conductor K π = (a : WithTop ℕ) := by
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  change GeneralLinear.SupercuspidalClass.{uV, uK} (F := K.Carrier) (n := k + 1) at π
  obtain ⟨A, rfl⟩ := Quotient.exists_rep π
  obtain ⟨ψ⟩ := padicUnitaryAdditiveCharacterExists K K.canonicalTopologicalData
  obtain ⟨a, ha⟩ := RankinSelberg.UnramifiedUnitary.exists_scale_hasIntegerConductor K ψ
  have hGeneric := RankinSelberg.SupercuspidalLFactorCharacterization.isGeneric_of_isSupercuspidal
    K (ψ.scale a) k A.obj A.property.1 A.property.2
  obtain ⟨m, -, hm, -⟩ := Conductor.genericConductor_isNewvectorConductor_of_supercuspidalPadic K
    Conductor.supercuspidalPadicConductorExponent (ψ.scale a) ha A.obj.representation hGeneric
    A.property.2
  have hLevel : Conductor.HasNewvectorLevel A.obj.representation := ⟨m, hm.1⟩
  refine ⟨Conductor.newvectorConductor _ hLevel, ?_⟩
  change GeneralLinear.SupercuspidalClass.firstFixedLevel A.isoClass = _
  rw [GeneralLinear.SupercuspidalClass.firstFixedLevel_isoClass,
    Conductor.firstFixedLevel_of_hasNewvectorLevel _ hLevel]

/-- A surjective numerical injection gives a bijection on unramified-twist
orbit strata of each exact conductor, provided Artin conductors exist. -/
def conductorOrbitEquiv
    {φ : IrreducibleWeilClass.{uK, uW} K k.succPNat →
      SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat}
    (hφ : IsNumericalInjection K φ) (hSurj : Function.Surjective φ)
    (hArtin : ∀ σ : IrreducibleWeilClass.{uK, uW} K k.succPNat,
      ∃ b : ℕ, HasArtinConductor K σ b) (a : ℕ) :
    weilOrbitStratum.{uK, uW} K k a ≃ supercuspidalOrbitStratum.{uK, uV} K k a := by
  let A := {σ : IrreducibleWeilClass.{uK, uW} K k.succPNat // HasArtinConductor K σ a}
  let toWeil (σ : A) : weilOrbitStratum.{uK, uW} K k a :=
    ⟨_, ⟨σ.val, rfl, σ.property⟩⟩
  let toSupercuspidal (σ : A) : supercuspidalOrbitStratum.{uK, uV} K k a :=
    ⟨_, ⟨φ σ.val, rfl, hφ.2.1 σ.val a σ.property⟩⟩
  refine FiniteRepresentation.equivOfSameFibers toWeil toSupercuspidal ?_ ?_ ?_
  · rintro ⟨c, σ, hσc, hσ⟩
    exact ⟨⟨σ, hσ⟩, Subtype.ext hσc⟩
  · rintro ⟨c, π, hπc, hπ⟩
    obtain ⟨σ, rfl⟩ := hSurj π
    obtain ⟨b, hb⟩ := hArtin σ
    have hab : b = a := WithTop.coe_injective ((hφ.2.1 σ b hb).symm.trans hπ)
    exact ⟨⟨σ, hab ▸ hb⟩, Subtype.ext hπc⟩
  · intro σ τ
    simp only [toWeil, toSupercuspidal, Subtype.ext_iff, weilOrbitClass_eq_iff,
      supercuspidalOrbitClass_eq_iff, ← hφ.2.2, hφ.1.eq_iff]

end Langlands.Henniart.Numerical
