import Langlands.Analysis.Local.QuotientAutomorphismProof
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.HaarConjugacy
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentCentralizerDeterminant
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalHomogeneityStatement
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentScalarConjugation
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarAutomorphism

/-! # Harish-Chandra's homogeneity of nilpotent orbital integrals -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory MeasureTheory.Measure Module QuotientIntegration Set UnitConjugation
open scoped ENNReal NNReal

private def unitConjugation {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    (u : Aˣ) : Aˣ ≃ₜ* Aˣ where
  toMulEquiv := MulAut.conj u
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

private theorem unit_mem_centralizer_iff {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (N : A) (g : Aˣ) :
    g ∈ conjugationCentralizer N ↔ (g : A) ∈ Subalgebra.centralizer F ({N} : Set A) := by
  rw [mem_conjugationCentralizer_iff, mem_centralizer_singleton_iff, eq_comm]

/-- The units of the associative centralizer are the group centralizer, with its subspace
topology. -/
private def centralizerUnitsEquiv (F : Type*) {A : Type*} [Field F] [Ring A] [Algebra F A]
    [TopologicalSpace A] (N : A) :
    (Subalgebra.centralizer F ({N} : Set A))ˣ ≃ₜ* conjugationCentralizer N where
  toFun g := ⟨Units.map (Subalgebra.centralizer F ({N} : Set A)).val.toMonoidHom g,
    (unit_mem_centralizer_iff (F := F) N _).2 g.val.property⟩
  invFun h :=
    { val := ⟨(h.val : A), (unit_mem_centralizer_iff (F := F) N _).1 h.property⟩
      inv := ⟨(↑(h.val⁻¹) : A),
        (unit_mem_centralizer_iff (F := F) N _).1 ((conjugationCentralizer N).inv_mem h.property)⟩
      val_inv := Subtype.ext h.val.val_inv
      inv_val := Subtype.ext h.val.inv_val }
  left_inv g := Units.ext (Subtype.ext rfl)
  right_inv h := Subtype.ext (Units.ext rfl)
  map_mul' g h := Subtype.ext (Units.ext rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact continuous_subtype_val.comp Units.continuous_val
    · exact continuous_subtype_val.comp Units.continuous_coe_inv
  continuous_invFun := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
    · exact (Units.continuous_coe_inv.comp continuous_subtype_val).subtype_mk _

universe u v

/-- Homogeneity on a subgroup orbit when a conjugator for square dilation belongs to
the subgroup. -/
theorem subgroupNilpotentOrbitalHomogeneityOfConjugator
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (N : A) (Γ : Subgroup Aˣ) [Γ.Normal] (hΓ : IsOpen (Γ : Set Aˣ))
    [MeasurableSpace (LeftQuotient (conjugationCentralizer N))]
    [BorelSpace (LeftQuotient (conjugationCentralizer N))]
    (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure (conjugationCentralizer N)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer N)))
    (hν : IsCompatible (conjugationCentralizer N) μG μH ν)
    (hconv : OrbitalIntegralConverges N ν) (t : Fˣ) (u : Aˣ) (huΓ : u ∈ Γ)
    (hu : conjugationLinearEquiv F u N = (↑(t ^ 2) : F) • N) (f : SchwartzBruhat A) :
    subgroupOrbitalDistribution N Γ ν hconv (scalarDilation (t ^ 2) f) =
      ((distribHaarChar F t : ℝ) : ℂ) ^ (finrank F A - finrank F (Subalgebra.centralizer F {N})) *
        subgroupOrbitalDistribution N Γ ν hconv f := by
  let _ := IsModuleTopology.toContinuousSMul F A
  let _ : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let _ : T2Space A := t2Space_of_finiteDimensional F A
  let _ : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  let _ : T2Space F := LocalFieldTopology.t2Space F
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let _ : LocallyCompactSpace Aˣ := hval.locallyCompactSpace
  let _ : T2Space Aˣ := hval.isEmbedding.t2Space
  let _ : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  let C := Subalgebra.centralizer F ({N} : Set A)
  let H := conjugationCentralizer N
  let d := finrank F A - finrank F C
  have hH : IsClosed (H : Set Aˣ) := by
    change IsClosed {g : Aˣ | g ∈ conjugationCentralizer N}
    simp only [mem_conjugationCentralizer_iff]
    exact isClosed_eq (Units.continuous_val.mul continuous_const)
      (continuous_const.mul Units.continuous_val)
  let _ : LocallyCompactSpace H := hH.locallyCompactSpace
  let _ : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set Aˣ)
  let _ : μG.Regular := inferInstance
  let _ : μH.Regular := inferInstance
  let α := unitConjugation u
  have hs := Units.ne_zero (t ^ 2)
  have hα (g : Aˣ) : α g ∈ H ↔ g ∈ H := by
    rw [unit_mem_centralizer_iff (F := F), unit_mem_centralizer_iff (F := F)]
    exact conjugation_mem_centralizer_iff hs hu (g : A)
  let β := subgroupAutomorphism H α hα
  let E := conjugationCentralizerLinearEquiv hs hu
  have hGmod : mulEquivHaarChar α = 1 := by
    rw [mulEquivHaarChar_units_eq_det α (conjugationLinearEquiv F u) (fun _ => rfl)]
    have hsq : LinearEquiv.det (conjugationLinearEquiv F u) ^ 2 = 1 := by
      rw [pow_two]
      exact det_conjugationLinearEquiv_mul_self
        (isInvariantPairing_traceFormPairing (F := F) (A := A)) u
    apply (sq_eq_sq₀ zero_le zero_le).mp
    simpa only [map_pow, map_one, one_pow] using congrArg (distribHaarChar F) hsq
  have hHmod : mulEquivHaarChar β = distribHaarChar F t ^ d := by
    let _ : IsModuleTopology F C := isModuleTopology_submodule C.toSubmodule
    let _ : IsTopologicalRing C := IsModuleTopology.isTopologicalRing F C
    let _ : MeasurableSpace C := borel C
    let _ : BorelSpace C := ⟨rfl⟩
    let _ : MeasurableSpace Cˣ := borel Cˣ
    let _ : BorelSpace Cˣ := ⟨rfl⟩
    let i := centralizerUnitsEquiv F N
    let _ : LocallyCompactSpace Cˣ := i.toHomeomorph.isOpenEmbedding.locallyCompactSpace
    let αC := (i.trans β).trans i.symm
    have hi (g : Cˣ) : i (αC g) = β (i g) := i.apply_symm_apply _
    rw [← Geometric.haarChar_eq_of_conjugacy i αC β hi, mulEquivHaarChar_units_eq_det αC E]
    · apply (sq_eq_sq₀ zero_le zero_le).mp
      simpa only [map_pow] using congrArg (distribHaarChar F) (det_conjugationCentralizer_sq t hu)
    · intro g
      apply Subtype.ext
      exact congrArg (fun h : H => (h.val : A)) (hi g)
  let φ := quotientAutomorphism H α hα
  have hmap := hν.map_quotientAutomorphism H hH α hα
  change Measure.map φ ν = ((mulEquivHaarChar β / mulEquivHaarChar α : ℝ≥0) : ℝ≥0∞) • ν
    at hmap
  rw [hHmod, hGmod, div_one] at hmap
  let B := subgroupOrbitCell H Γ
  have hφB : φ ⁻¹' B = B := by
    ext q
    induction q using Quotient.inductionOn with
    | _ g =>
      change leftQuotientMap H (u * g * u⁻¹) ∈ B ↔ leftQuotientMap H g ∈ B
      have hB (x : Aˣ) : leftQuotientMap H x ∈ B ↔ x ∈ H ⊔ Γ :=
        Set.ext_iff.mp (preimage_subgroupOrbitCell H Γ) x
      have h : u ∈ H ⊔ Γ := (show Γ ≤ H ⊔ Γ from le_sup_right) huΓ
      rw [hB, hB, (H ⊔ Γ).mul_mem_cancel_right ((H ⊔ Γ).inv_mem h),
        (H ⊔ Γ).mul_mem_cancel_left h]
  have hmapB : Measure.map φ (ν.restrict B) =
      ((distribHaarChar F t ^ d : ℝ≥0) : ℝ≥0∞) • ν.restrict B := by
    have h := Measure.restrict_map (μ := ν) φ.toMeasurableEquiv.measurable
      (isClopen_subgroupOrbitCell H Γ hΓ).2.measurableSet
    change (Measure.map φ ν).restrict B = Measure.map φ (ν.restrict (φ ⁻¹' B)) at h
    rw [hφB, hmap, Measure.restrict_smul] at h
    exact h.symm
  have huinv : conjugationLinearEquiv F u⁻¹ N = (t ^ 2)⁻¹ • N := by
    have h := congrArg (conjugationLinearEquiv F u⁻¹) hu
    have he (X : A) : conjugationLinearEquiv F u⁻¹ (conjugationLinearEquiv F u X) = X := by
      simp [mul_assoc]
    rw [he, map_smul] at h
    change N = (t ^ 2) • conjugationLinearEquiv F u⁻¹ N at h
    calc
      _ = (t ^ 2)⁻¹ • ((t ^ 2) • conjugationLinearEquiv F u⁻¹ N) := by
        rw [smul_smul, inv_mul_cancel, one_smul]
      _ = _ := congrArg ((t ^ 2)⁻¹ • ·) h.symm
  have hf (q : LeftQuotient H) :
      orbitalIntegrand N (scalarDilation (t ^ 2) f) q =
        orbitalIntegrand N f (rightTranslate H u (φ q)) := by
    induction q using Quotient.inductionOn with
    | _ g =>
      rw [show φ (Quotient.mk _ g) = Quotient.mk _ (α g) from rfl, rightTranslate_mk,
        orbitalIntegrand_mk, orbitalIntegrand_mk]
      change f ((t ^ 2)⁻¹ • ((↑(g⁻¹) : A) * N * (g : A))) =
        f ((↑((α g * u)⁻¹) : A) * N * (↑(α g * u) : A))
      have hgu : α g * u = u * g := by
        change (u * g * u⁻¹) * u = u * g
        simp [mul_assoc]
      rw [hgu]
      simp only [mul_inv_rev, Units.val_mul]
      rw [show ((↑(g⁻¹) : A) * (↑(u⁻¹) : A)) * N * ((u : A) * (g : A)) =
        (↑(g⁻¹) : A) * conjugationLinearEquiv F u⁻¹ N * (g : A) by
          simp only [conjugationLinearEquiv_apply, inv_inv, mul_assoc], huinv,
        mul_smul_comm, smul_mul_assoc]
  simp only [subgroupOrbitalDistribution_apply]
  change (∫ q, orbitalIntegrand N (scalarDilation (t ^ 2) f) q ∂ν.restrict B) =
    _ * ∫ q, orbitalIntegrand N f q ∂ν.restrict B
  simp_rw [hf]
  have hpullback :
      (∫ q, orbitalIntegrand N f (rightTranslate H u (φ q)) ∂ν.restrict B) =
        ∫ q, orbitalIntegrand N f (rightTranslate H u q) ∂Measure.map φ (ν.restrict B) :=
    (integral_map_equiv φ.toMeasurableEquiv (fun q => orbitalIntegrand N f (rightTranslate H u q))).symm
  rw [hpullback]
  have htranslate : (∫ q, orbitalIntegrand N f (rightTranslate H u q) ∂ν.restrict B) =
      ∫ q, orbitalIntegrand N f q ∂ν.restrict B :=
    (measurePreserving_rightTranslate_restrict_subgroupOrbitCell H Γ hΓ ν huΓ
      (hν.right_invariant u)).integral_comp
      (rightTranslate H u).toMeasurableEquiv.measurableEmbedding _
  rw [hmapB, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, htranslate]
  simp only [NNReal.coe_pow, Complex.ofReal_pow, d, C]

/-- **Harish-Chandra's Lemma 3.2** for the unit group of a finite-dimensional semisimple
local algebra. -/
theorem lieAlgebraNilpotentOrbitalHomogeneity :
    LieAlgebraNilpotentOrbitalHomogeneityStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ N hN _ _ μG _ μH _ _ ν hν hconv t f
  let _ : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  obtain ⟨u, hu⟩ := nilpotentScalarConjugation (F := F) hN (t ^ 2)
  have hcell := subgroupOrbitCell_eq_univ (conjugationCentralizer N) (⊤ : Subgroup Aˣ) (by simp)
  simpa only [subgroupOrbitalDistribution_apply, hcell, restrict_univ, orbitalDistribution_apply]
    using subgroupNilpotentOrbitalHomogeneityOfConjugator F N ⊤ isOpen_univ
      μG μH ν hν hconv t u (Subgroup.mem_top _) hu f

end Langlands.HarmonicAnalysis
