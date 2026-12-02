import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.RankinSelberg.HighlyRamified.UniverseTransport
import Langlands.Representation.Smooth.SmallRealizationProof
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.Group.GL.LocalFieldTopology

/-! # Local character values and small carriers under change of local model -/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory Langlands.HarmonicAnalysis

universe u v w

section Character

variable {G : Type u} {H : Type v} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- The local character value pulls back under the actual topological group equivalence. -/
theorem HasCharacterValue.comp_equiv {ρ : Representation ℂ H V} {hρ : IsAdmissible ρ}
    (e : G ≃ₜ* H) {g : G} {c : ℂ} (h : HasCharacterValue ρ hρ (e g) c) :
    HasCharacterValue (ρ.comp e.toMonoidHom) (isAdmissible_comp_continuousMulEquiv ρ e hρ) g c := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  intro m _
  let := e.isHaarMeasure_map m
  obtain ⟨U, hU, hUg, hval⟩ := h (m.map e)
  refine ⟨e ⁻¹' U, hU.preimage e.continuous, hUg, fun f hf => ?_⟩
  let f' := Hecke.TestFunction.pullback e.symm.toHomeomorph f
  have hf' : Function.support (f' : H → ℂ) ⊆ U := by
    intro y hy
    have hx : e.symm y ∈ Function.support (f : G → ℂ) := hy
    have hxy : e (e.symm y) ∈ U := hf hx
    simpa only [e.apply_symm_apply] using hxy
  have hint : (∫ y, f' y ∂m.map e) = ∫ x, f x ∂m := by
    calc
      _ = ∫ x, f' (e x) ∂m := integral_map_equiv e.toHomeomorph.toMeasurableEquiv _
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => congrArg (fun y => f y) (e.symm_apply_apply x)
  rw [Langlands.BaseChange.distribution_comp_equiv e m ρ hρ _ f, hval f' hf', hint]

end Character

section SquareIntegrable

variable {F : Type u} {F' : Type v}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
  {n : ℕ} {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- Square integrability for all Haar measures of the central quotient is preserved by a
change of topological general linear group model. -/
theorem IsSquareIntegrable.comp_equiv {ρ : Representation ℂ (GeneralLinear n F) V}
    (h : IsSquareIntegrable ρ) (e : GeneralLinear n F' ≃ₜ* GeneralLinear n F) :
    IsSquareIntegrable (ρ.comp e.toMonoidHom) := by
  let := centralQuotientMeasurableSpace F n
  let := centralQuotientBorelSpace F n
  let := centralQuotientMeasurableSpace F' n
  let := centralQuotientBorelSpace F' n
  intro m _
  let := (centralQuotientCongr e).isHaarMeasure_map m
  exact isSquareIntegrableModCenter_comp_continuousMulEquiv ρ e m (h _)

end SquareIntegrable

section Division

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [TopologicalSpace D] [IsModuleTopology F D]

include F in
/-- For a finite-dimensional division algebra over a nonarchimedean local field, the unit
group is second countable in the given module topology. -/
theorem divisionUnits_secondCountableTopology : SecondCountableTopology Dˣ := by
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.secondCountableTopology F
  let : SecondCountableTopology D :=
    (coordinateHomeomorph F D (Module.finBasis F D)).secondCountableTopology
  exact (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := F) (A := D)).isEmbedding.secondCountableTopology

/-- A division representation with its given scalar character has an equivalent realization
in `Type`, suitable for a local factor of an automorphic representation. -/
theorem exists_small_divisionRepresentation
    (π : SmoothRep.{0, u, w} ℂ Dˣ) (hπ : π.representation.IsIrreducible)
    (hπa : IsAdmissible π.representation) {ω : Fˣ →* ℂˣ}
    (hω : Classification.HasScalarCharacter π.representation (Units.map (algebraMap F D)) ω) :
    ∃ τ : SmoothRep.{0, u, 0} ℂ Dˣ,
      τ.representation.IsIrreducible ∧ IsAdmissible τ.representation ∧
      Classification.HasScalarCharacter τ.representation (Units.map (algebraMap F D)) ω ∧
      Nonempty (π.representation.Equiv τ.representation) := by
  let := units_isTopologicalGroup F D
  let := divisionUnits_secondCountableTopology F D
  obtain ⟨τ, hτ, ⟨e⟩⟩ := exists_irreducible_smoothRep_equiv_of_separable.{u, w, 0} π hπ
  exact ⟨τ, hτ, isAdmissible_of_equiv e hπa, RankinSelberg.HighlyRamified.hasScalarCharacter_of_equiv e hω, ⟨e⟩⟩

end Division

end Langlands.JacquetLanglands
