import Langlands.Stabilization.Ordinary.Spectral.MatrixCompression
import Langlands.Stabilization.Ordinary.Spectral.CentralScalars

/-! Recovery of continuous inducing weights using restrictions of ordinary tests. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 95000

open Set Filter MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.UnitaryExpansion

open LeviInputs.Level ContinuousInduction
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

universe w u v
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,v} L Q t)

/-- Finite actions covering the regular proper labels. Each subspace has
its own essential dimension bound. -/
structure MatrixIdentification {ι : Type*}
    (C : ι → LevelCompression (E.ops.measures S.ambient)) : Prop where
  full : ∀ i, ∀ π ∈ range E.label, 0 < Module.finrank ℂ ((C i).space π) →
    Function.Surjective ((C i).restrict π)
  distinct : ∀ i, InjOn (fun π => LinearMap.ker ((C i).restrict π))
    {π ∈ range E.label | 0 < Module.finrank ℂ ((C i).space π)}
  cover : ∀ π ∈ range E.label, ∃ i, 0 < Module.finrank ℂ ((C i).space π)
  borel : ∀ i (f : (C i).tests), Measurable (E.transform f.val)
  continuous : ∀ i (f : (C i).tests) M (h : M < S.ambient) (ρ : E.families.disc M),
    Continuous (E.families.inducedValue h.le (E.transform f.val) ρ)
  bounded : ∀ i, ∃ N : ℕ, ∀ᵐ π ∂E.properμ, Module.finrank ℂ ((C i).space π) ≤ N

/-- Recover the proper transpose without requiring an ambient weight comparison. -/
theorem proper_of_weights (A : ContinuousInduction E.families S.ambient)
    (hw : ∀ M (h : M < S.ambient) (ρ : E.families.disc M),
      A.weight h.le ρ = E.outside.weight h.le ρ) :
    A.proper = E.difference := by
  funext π
  have he : A.proper π = ∑' x, (InducingSum.proper E.outside S.ambient π).row x := by
    rw [InducingSum.proper_row]
    apply tsum_congr
    intro x
    have h : x.val.source < S.ambient := lt_of_le_of_ne x.val.le x.property
    exact congrArg (S.weight S.ambient x.val.source * ·)
      (congrFun (hw _ h x.val.rho) x.val.twist)
  rw [he, difference]
  by_cases hπ : π ∈ E.families.disc S.ambient
  · have := E.finite_at_disc π hπ
    have : Finite (InducingSum.proper E.outside S.ambient π).Occ :=
      inferInstanceAs (Finite ↥((InducingSum.diagonalSet E.families S.ambient π)ᶜ : Set _))
    let _ := Fintype.ofFinite (InducingSum.proper E.outside S.ambient π).Occ
    have hs := (hasSum_fintype (InducingSum.proper E.outside S.ambient π).row).summable.hasSum
    rw [InducingSum.proper_row] at hs
    have hd := (InducingSum.diagonal_hasSum E.outside S.ambient π).add_compl hs
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hd.tsum_eq.symm)
  · rw [InducingSum.diagonal, dite_eq_right hπ, sub_zero, InducingSum.proper_row]
    apply Subtype.val_injective.tsum_eq
    intro x _
    exact ⟨⟨x, fun hx => hπ (InducingSum.mem_disc_of_diagonal S.ambient π x hx)⟩, rfl⟩

/-- Equality of the proper weights gives absolute convergence on the entire
test space by pulling back the integrable ordinary density. -/
theorem absolute_of_weights (A : ContinuousInduction E.families S.ambient)
    (hw : ∀ M (h : M < S.ambient) (ρ : E.families.disc M),
      A.weight h.le ρ = E.outside.weight h.le ρ) (f : L.Tests S.ambient) :
    E.AbsoluteBranches A f := by
  intro M h
  let g (π : L.Rep S.ambient) := spectralCoefficient E.outside S.ambient π * E.transform f π
  have hi := integrable_finsetSum_measure.mp (E.integrable_proper f) M
    (Finset.mem_erase.mpr ⟨h.ne,Finset.mem_univ _⟩)
  rw [InducingFamilies.part, dite_eq_left h.le, integrable_smul_measure
    (S.measureWeight_ne_zero _ _) (S.measureWeight_ne_top _ _),
    InducingFamilies.induced, integrable_sum_measure_iff] at hi
  have eq (ρ : E.families.disc M) :
      g ∘ E.families.branch h.le ρ =ᵐ[E.families.axis h.le] E.branchTerm A f h.le ρ := by
    filter_upwards [E.families.inducedValue_ae h.le (E.transform f) ρ, E.regular M h.le ρ]
      with ξ he hr
    exact congrArg₂ (· * ·) ((E.outside.coefficient_regular hr).trans
      (congrFun (hw M h ρ) ξ).symm) he.symm
  refine ⟨fun ρ => ((hi.1 ρ).comp_aemeasurable (E.families.measurable h.le ρ)).congr (eq ρ),
    hi.2.congr fun ρ => ?_⟩
  rw [integral_map (E.families.measurable h.le ρ) (hi.1 ρ).norm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [eq ρ] with ξ hξ using congrArg norm hξ

namespace MatrixIdentification

variable {E} {ι : Type*} {C : ι → LevelCompression (E.ops.measures S.ambient)}
    (H : E.MatrixIdentification C)
include H

theorem pullback (i : ι) (f : (C i).tests) : Continuous (E.transform f.val ∘ E.label) := by
  apply continuous_sigma
  intro M
  apply continuous_sigma
  intro ρ
  refine ((H.continuous i f M.val M.property ρ).comp
    (continuous_subtype_val (p := fun ξ => ξ ∈ E.good M.property ρ))).congr ?_
  intro ξ
  change E.families.inducedValue M.property.le (E.transform f.val) ρ ξ.val =
    E.transform f.val (E.families.branch M.property.le ρ ξ.val)
  simp [InducingFamilies.inducedValue, ξ.property.1]

variable [StandardBorelSpace (L.Rep S.ambient)]

theorem unique {a b : L.Rep S.ambient → ℂ}
    (ha : ∀ i (f : (C i).tests), Integrable (fun π => a π * E.transform f.val π) E.properμ)
    (hb : ∀ i (f : (C i).tests), Integrable (fun π => b π * E.transform f.val π) E.properμ)
    (he : ∀ i (f : (C i).tests), ∫ π, a π * E.transform f.val π ∂E.properμ =
      ∫ π, b π * E.transform f.val π ∂E.properμ) : a =ᵐ[E.properμ] b := by
  obtain ⟨s,hs,hr,hμ⟩ := E.carrier
  have ht (i : ι) (f : (C i).tests) (π : L.Rep S.ambient) :
      (C i).matrices.tr π f = E.transform f.val π :=
    (C i).ordinary π (E.ops.traceable S.ambient π) f
  refine MatrixTests.unique_of_cover (fun i => (C i).matrices) hs hμ hr ?_ ?_ ?_ ?_ ?_
  · intro i
    refine (C i).localData (E.ops.traceable S.ambient)
      (fun π hπ => H.full i π (hr hπ))
      ?_ (H.borel i) (H.pullback i) (H.bounded i)
    intro π hπ σ hσ he
    exact H.distinct i ⟨hr hπ.1,hπ.2⟩ ⟨hr hσ.1,hσ.2⟩ he
  · intro π hπ
    obtain ⟨i,hi⟩ := H.cover π (hr hπ)
    exact mem_iUnion.mpr ⟨i,(C i).visible_of_full π hi (H.full i π (hr hπ) hi)⟩
  · intro i f
    simp_rw [ht i f]
    exact ha i f
  · intro i f
    simp_rw [ht i f]
    exact hb i f
  · intro i f
    simp_rw [ht i f]
    exact he i f

variable (A : ContinuousInduction E.families S.ambient)
    (ha : ∀ {M : S.Levi} (k : M < S.ambient), A.Regular k.le)
    (hb : ∀ i (f : (C i).tests), E.AbsoluteBranches A f.val)
include ha hb

theorem coefficients (he : ∀ i (f : (C i).tests), E.sumBranches A f.val = E.induced f.val) :
    A.coefficient =ᵐ[E.properμ] spectralCoefficient E.outside S.ambient :=
  H.unique (fun i f => (E.integrate_branches A ha f.val (hb i f)).1)
    (fun _ f => E.integrable_proper f.val)
    (fun i f => (E.integrate_branches A ha f.val (hb i f)).2.trans
      ((he i f).trans (E.induced_integral f.val)))

theorem weight (he : ∀ i (f : (C i).tests), E.sumBranches A f.val = E.induced f.val)
    {M : S.Levi} (k : M < S.ambient) (ρ : E.families.disc M)
    (hc : Continuous (E.outside.weight k.le ρ)) :
    A.weight k.le ρ = E.outside.weight k.le ρ := by
  have := E.families.haar k.le
  have hg : ∀ᵐ π ∂E.properμ, A.coefficient π = spectralCoefficient E.outside S.ambient π :=
    H.coefficients A ha hb he
  rw [properμ, properMeasure, ae_finsetSum_measure_iff] at hg
  have hi := hg M (Finset.mem_erase.mpr ⟨k.ne, Finset.mem_univ _⟩)
  rw [InducingFamilies.part, dite_eq_left k.le, ae_iff, Measure.smul_apply,
    smul_eq_mul, mul_eq_zero] at hi
  have hj := ae_iff.mpr (hi.resolve_left (S.measureWeight_ne_zero _ _))
  rw [InducingFamilies.induced, Measure.ae_sum_iff] at hj
  refine Measure.eq_of_ae_eq (μ := E.families.axis k.le) ?_ (A.continuous k.le ρ) hc
  filter_upwards [A.generic k.le ρ (ha k), ae_of_ae_map (E.families.measurable k.le ρ)
    (hj ρ), E.regular M k.le ρ] with ξ hξ hπ hr
  exact hξ.symm.trans (hπ.trans (E.outside.coefficient_regular hr))

variable (hc : ∀ M (k : M < S.ambient) (ρ : E.families.disc M),
    Continuous (E.outside.weight k.le ρ))
include hc

theorem tested_iff :
    (∀ i (f : (C i).tests), E.sumBranches A f.val = E.induced f.val) ↔
      ∀ M (k : M < S.ambient) (ρ : E.families.disc M),
        A.weight k.le ρ = E.outside.weight k.le ρ :=
  ⟨fun he M k ρ => H.weight A ha hb he k ρ (hc M k ρ),
    fun hw _ f => E.sumBranches_of_weights A hw f.val⟩

theorem recover (he : ∀ i (f : (C i).tests), E.sumBranches A f.val = E.induced f.val) :
    (∀ f, E.AbsoluteBranches A f) ∧
      (∀ f, E.sumBranches A f = E.induced f) ∧ A.proper = E.difference := by
  have hw := (H.tested_iff A ha hb hc).mp he
  exact ⟨E.absolute_of_weights A hw, E.sumBranches_of_weights A hw, E.proper_of_weights A hw⟩

end MatrixIdentification
end Langlands.Stabilization.Ordinary.Spectral.UnitaryExpansion
