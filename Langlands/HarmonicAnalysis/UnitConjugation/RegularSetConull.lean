import Langlands.Analysis.Local.PolynomialZeroSet
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # The regular locus has full additive Haar measure -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter MeasureTheory Set _root_.Topology

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every additive Haar measure on a finite-dimensional associative local
algebra gives full measure to the regular locus. -/
def RegularSetConullStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
    [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    ∀ (μ : Measure A) [μ.IsAddHaarMeasure], ∀ᵐ x ∂μ, x ∈ regularSet F A

theorem regularSetConull : RegularSetConullStatement.{u, v} := by
  classical
  intro F _ _ _ _ A _ _ _ _ _ _ _ μ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : SecondCountableTopology F := GeneralLocalField.secondCountableTopology F
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have : IsTopologicalAddGroup A := IsModuleTopology.isTopologicalAddGroup F A
  let b := Module.finBasis F A
  let L := (LieAlgebra.ad F A).toLinearMap
  let P := (LinearMap.polyCharpoly L b).coeff (lieAlgebraRank F A)
  let e := finiteDimensionalCoordinates F A
  have hEta (x : A) : adjointEta F x = MvPolynomial.eval (e x) P := by
    change adjointEta F x = MvPolynomial.eval (b.repr x) P
    have h := LinearMap.polyCharpoly_coeff_eval L b x (lieAlgebraRank F A)
    simpa only [P, adjointEta, L,
      LieHom.coe_toLinearMap, adjointEndomorphism_eq_ad] using h.symm
  obtain ⟨x, hx⟩ := regularSet_nonempty (A := A) F
  have hP : P ≠ 0 := fun hp => hx (by rw [hEta, hp, map_zero])
  let μF : Measure F := Measure.addHaar
  let ν := Measure.pi fun _ : Fin (Module.finrank F A) => μF
  let μ' := ν.map e.symm
  have : μF.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure F).IsAddHaarMeasure
  have : ν.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : μ'.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  have hμ : μ ≪ μ' := by
    rw [Measure.isAddLeftInvariant_eq_smul μ μ']
    exact Measure.smul_absolutelyContinuous
  apply hμ.ae_le
  apply (ae_map_iff e.symm.continuous.measurable.aemeasurable
    (isOpen_regularSet F A).measurableSet).2
  filter_upwards [Langlands.Analysis.ae_eval_ne_zero μF (Module.finrank F A) P hP] with t ht
  change adjointEta F (e.symm t) ≠ 0
  rw [hEta, e.apply_symm_apply]
  exact ht

end Langlands.HarmonicAnalysis.UnitConjugation
