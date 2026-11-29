import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.HaarConjugacy
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentCentralizerDeterminant
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.UnitGroupUnimodularity

/-! # Unimodular stabilizers and compatible measures on orbital quotients -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Langlands.Haar MeasureTheory MeasureTheory.Measure QuotientIntegration

universe u v

section CentralizerUnits

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [TopologicalSpace A]

omit [TopologicalSpace A] in
theorem unit_mem_associativeCentralizer_iff (x : A) (g : Aˣ) :
    (g : A) ∈ Subalgebra.centralizer F ({x} : Set A) ↔ g ∈ conjugationCentralizer x := by
  rw [mem_centralizer_singleton_iff, mem_conjugationCentralizer_iff, eq_comm]

/-- The units of the associative centralizer and the conjugation stabilizer have
the same topological group structure. -/
def associativeCentralizerUnitsEquiv (F : Type u) [Field F] [Algebra F A] (x : A) :
    (Subalgebra.centralizer F ({x} : Set A))ˣ ≃ₜ* conjugationCentralizer x where
  toFun g := ⟨Units.map (Subalgebra.centralizer F ({x} : Set A)).val.toMonoidHom g,
    (unit_mem_associativeCentralizer_iff x _).mp g.val.property⟩
  invFun h :=
    { val := ⟨(h.val : A), (unit_mem_associativeCentralizer_iff x _).mpr h.property⟩
      inv := ⟨((h.val⁻¹ : Aˣ) : A),
        (unit_mem_associativeCentralizer_iff x _).mpr ((conjugationCentralizer x).inv_mem h.property)⟩
      val_inv := Subtype.ext h.val.val_inv
      inv_val := Subtype.ext h.val.inv_val }
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' g h := Subtype.ext (map_mul _ g h)
  continuous_toFun := (continuous_subtype_val.units_map
    (Subalgebra.centralizer F ({x} : Set A)).val.toMonoidHom).subtype_mk _
  continuous_invFun := Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp continuous_subtype_val).subtype_mk _,
     (Units.continuous_coe_inv.comp continuous_subtype_val).subtype_mk _⟩

theorem isClosed_conjugationCentralizer [IsTopologicalRing A] [T2Space A] (x : A) :
    IsClosed (conjugationCentralizer x : Set Aˣ) := by
  change IsClosed {g : Aˣ | g ∈ conjugationCentralizer x}
  simp only [mem_conjugationCentralizer_iff]
  exact isClosed_eq (Units.continuous_val.mul continuous_const)
    (continuous_const.mul Units.continuous_val)

end CentralizerUnits

section Haar

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

include F in
/-- Conjugation stabilizers in the unit group of a local semisimple algebra are unimodular. -/
theorem conjugationCentralizerUnimodularity (x : A) [LocallyCompactSpace (conjugationCentralizer x)]
    (μ : Measure (conjugationCentralizer x)) [μ.IsHaarMeasure] [μ.Regular] :
    μ.IsMulRightInvariant := by
  let C := Subalgebra.centralizer F ({x} : Set A)
  let H := conjugationCentralizer x
  let : IsModuleTopology F C := isModuleTopology_submodule C.toSubmodule
  let : IsTopologicalRing C := IsModuleTopology.isTopologicalRing F C
  let : MeasurableSpace C := borel _
  let : BorelSpace C := ⟨rfl⟩
  let : MeasurableSpace Cˣ := borel _
  let : BorelSpace Cˣ := ⟨rfl⟩
  let e := associativeCentralizerUnitsEquiv F x
  let : LocallyCompactSpace Cˣ := e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  apply isMulRightInvariant_of_conjugationHaarChar_eq_one _ μ
  intro h
  obtain ⟨u, rfl⟩ := e.surjective h
  let α := conjugationContinuousMulEquiv u
  let β := conjugationContinuousMulEquiv (e u)
  have hCompat (g : Cˣ) : e (α g) = β (e g) := by
    change e (u * g * u⁻¹) = e u * e g * (e u)⁻¹
    rw [map_mul, map_mul, map_inv]
  have hFixed : conjugationLinearEquiv F (e u).val x = (↑((1 : Fˣ) ^ 2) : F) • x := by
    rw [one_pow, Units.val_one, one_smul]
    change conjugationHomeomorph (e u).val x = x
    rw [conjugationHomeomorph_eq_smul]
    exact (mem_conjugationCentralizer_iff_smul _ _).mp (e u).property
  let E := conjugationCentralizerLinearEquiv (Units.ne_zero ((1 : Fˣ) ^ 2)) hFixed
  change mulEquivHaarChar β = 1
  rw [← Geometric.haarChar_eq_of_conjugacy e α β hCompat,
    mulEquivHaarChar_units_eq_det α E (fun _ => Subtype.ext rfl)]
  have hDet : LinearEquiv.det E ^ 2 = 1 := by
    calc
      _ = ((1 : Fˣ) ^ (Module.finrank F A - Module.finrank F C)) ^ 2 :=
        det_conjugationCentralizer_sq (1 : Fˣ) hFixed
      _ = _ := by rw [one_pow, one_pow]
  apply (sq_eq_sq₀ zero_le zero_le).mp
  simpa only [map_pow, map_one, one_pow] using congrArg (distribHaarChar F) hDet

include F in
/-- Every orbit has a compatible quotient measure. The two Haar measures can be chosen
right invariant. -/
theorem exists_compatibleOrbitalMeasure (x : A) :
    ∃ (_ : MeasurableSpace (LeftQuotient (conjugationCentralizer x)))
      (_ : BorelSpace (LeftQuotient (conjugationCentralizer x)))
      (μG : Measure Aˣ) (_ : μG.IsHaarMeasure) (_ : μG.IsMulRightInvariant)
      (μH : Measure (conjugationCentralizer x)) (_ : μH.IsHaarMeasure) (_ : μH.IsMulRightInvariant)
      (ν : Measure (LeftQuotient (conjugationCentralizer x))),
      IsCompatible (conjugationCentralizer x) μG μH ν := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  let : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  let H := conjugationCentralizer x
  have hH : IsClosed (H : Set Aˣ) := isClosed_conjugationCentralizer x
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set Aˣ))
  let : MeasurableSpace (LeftQuotient H) := borel _
  let : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let μG : Measure Aˣ := haar
  let μH : Measure H := haar
  let : μG.IsMulRightInvariant := unitGroupUnimodularity F A μG
  let : μH.IsMulRightInvariant := conjugationCentralizerUnimodularity F x μH
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH μG μH
  exact ⟨borel _, ⟨rfl⟩, μG, inferInstance, inferInstance, μH, inferInstance, inferInstance, ν, hν⟩

end Haar

/-- For the unit group of a local semisimple algebra of characteristic zero,
every orbital quotient admits a compatible measure for two-sided Haar measures. -/
def CompatibleOrbitalMeasuresStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    ∀ x : A,
      ∃ (_ : MeasurableSpace (LeftQuotient (conjugationCentralizer x)))
        (_ : BorelSpace (LeftQuotient (conjugationCentralizer x)))
        (μG : Measure Aˣ) (_ : μG.IsHaarMeasure) (_ : μG.IsMulRightInvariant)
        (μH : Measure (conjugationCentralizer x)) (_ : μH.IsHaarMeasure) (_ : μH.IsMulRightInvariant)
        (ν : Measure (LeftQuotient (conjugationCentralizer x))),
        IsCompatible (conjugationCentralizer x) μG μH ν

theorem compatibleOrbitalMeasures : CompatibleOrbitalMeasuresStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ x
  exact exists_compatibleOrbitalMeasure F x

end Langlands.HarmonicAnalysis.UnitConjugation
