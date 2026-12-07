import Langlands.Algebra.CentralSimple.MaximalEtaleGeometricComparison
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.HarmonicAnalysis.UnitConjugation.CompatibleOrbitalMeasures
import Langlands.HarmonicAnalysis.UnitConjugation.ReducedTraceUnitHaar
import Langlands.HarmonicAnalysis.UnitConjugation.SeparableOrbitalPoint
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Etale.Field

/-! # Generators and quotient measures for elliptic scaling rays -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter MeasureTheory MeasureTheory.Measure QuotientIntegration CentralSimple _root_.Topology
open scoped Topology

universe u

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local instance ellipticRaySubgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H :=
  Subtype.borelSpace (· ∈ H)

section Generator

variable {F T : Type u} [Field F] [Field T] [Algebra F T]

/-- A finite separable extension has a generator as an algebra. -/
theorem exists_generator_of_finite_separable [FiniteDimensional F T]
    [Algebra.IsSeparable F T] : ∃ a : T, Algebra.adjoin F {a} = ⊤ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element F T
  refine ⟨a, ?_⟩
  rw [← IntermediateField.adjoin_toSubalgebra, ha, IntermediateField.top_toSubalgebra]

/-- Scaling a generator by a base-field unit preserves the algebra it generates. -/
theorem adjoin_singleton_units_smul (t : Fˣ) (a : T) :
    Algebra.adjoin F {t • a} = Algebra.adjoin F {a} := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton F a) (t : F)
  · apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    change a ∈ Algebra.adjoin F {t • a}
    simpa only [← Units.smul_def, inv_smul_smul] using
      Subalgebra.smul_mem (Algebra.adjoin F {t • a})
        (Algebra.self_mem_adjoin_singleton F (t • a)) (↑t⁻¹ : F)

end Generator

section Contraction

variable {F : Type u} [NontriviallyNormedField F]

/-- A nontrivially normed field admits a contracting unit. -/
theorem exists_unit_norm_lt_one : ∃ t : Fˣ, ‖(t : F)‖ < 1 := by
  obtain ⟨t, h₀, h₁⟩ := NormedField.exists_norm_lt_one F
  exact ⟨Units.mk0 t (norm_pos_iff.mp h₀), h₁⟩

/-- Even powers of a contracting unit send a fixed vector to zero. -/
theorem tendsto_units_even_pow_smul_zero {T : Type u} [AddCommGroup T] [Module F T]
    [TopologicalSpace T] [ContinuousSMul F T] (t : Fˣ) (ht : ‖(t : F)‖ < 1) (a : T) :
    Tendsto (fun k : ℕ => t ^ (2 * k) • a) atTop (𝓝 0) := by
  have hnorm : ‖(t : F) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht (by decide)
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).smul
    (tendsto_const_nhds (x := a))
  simpa only [← pow_mul, Units.smul_def, Units.val_pow_eq_pow_val, zero_smul] using h

end Contraction

section Centralizer

variable {F T A : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [Field T] [Algebra F T] [FiniteDimensional F T]
  [TopologicalSpace T] [IsModuleTopology F T]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [T2Space A] [IsTopologicalRing A]

/-- The units of a maximal subfield act through the full unit centralizer of
any of its generators. The equivalence is induced by the given embedding. -/
def maximalSubfieldUnitCentralizer (hdim : Module.finrank F A = Module.finrank F T ^ 2)
    (j : T →ₐ[F] A) (a : T) (ha : Algebra.adjoin F {a} = ⊤) :
    Tˣ ≃ₜ* conjugationCentralizer (j a) := by
  letI : IsTopologicalRing T := IsModuleTopology.isTopologicalRing F T
  let f := Units.map j.toMonoidHom
  have hmem (t : Tˣ) : f t ∈ conjugationCentralizer (j a) := by
    rw [mem_conjugationCentralizer_iff]
    change j (t : T) * j a = j a * j (t : T)
    rw [← map_mul, ← map_mul, mul_comm (t : T) a]
  let g := f.codRestrict _ hmem
  have hEmb : IsEmbedding g := by
    let : T2Space F := LocalFieldTopology.t2Space F
    let : T2Space T := t2Space_of_finiteDimensional F T
    let : NontriviallyNormedField F := LocalGalois.localNormedField F
    let : CompleteSpace F := LocalGalois.localNormedField_complete F
    have hker : LinearMap.ker j.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr j.injective
    have h : IsClosedEmbedding (j : T → A) := by
      change IsClosedEmbedding (j.toLinearMap : T → A)
      exact LinearMap.isClosedEmbedding_of_injective (f := j.toLinearMap) hker
    have hf : IsClosedEmbedding f := h.units_map (f := j.toMonoidHom)
    exact IsEmbedding.subtypeVal.of_comp_iff.mp hf.isEmbedding
  have hSurj : Function.Surjective g := by
    intro x
    let : Algebra.FormallyEtale F T := Algebra.FormallyEtale.of_isSeparable F T
    let : Algebra.Etale F T :=
      ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    have hx : Commute (x.val : A) (j a) :=
      (mem_conjugationCentralizer_iff _ _).1 x.property
    have hc (z : T) : (x.val : A) * j z = j z * x.val := by
      have hz : z ∈ Algebra.adjoin F {a} := by rw [ha]; trivial
      obtain ⟨p, rfl⟩ := Algebra.adjoin_mem_exists_aeval F a hz
      rw [← Polynomial.aeval_algHom_apply]
      apply Algebra.commute_of_mem_adjoin_singleton_of_commute (R := F) _ hx
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p, rfl⟩
    obtain ⟨z, hz⟩ := maximalEtaleEmbedding_selfCentralizer hdim j j.injective _ hc
    have hz₀ : z ≠ 0 := by
      rintro rfl
      exact Units.ne_zero x.val ((map_zero j).symm.trans hz |>.symm)
    exact ⟨Units.mk0 z hz₀, Subtype.ext (Units.ext hz)⟩
  let e := hEmb.toHomeomorphOfSurjective hSurj
  exact
    { toEquiv := e.toEquiv
      map_mul' := map_mul g
      continuous_toFun := e.continuous
      continuous_invFun := e.symm.continuous }

@[simp]
theorem maximalSubfieldUnitCentralizer_val (hdim : Module.finrank F A = Module.finrank F T ^ 2)
    (j : T →ₐ[F] A) (a : T) (ha : Algebra.adjoin F {a} = ⊤) (t : Tˣ) :
    (maximalSubfieldUnitCentralizer hdim j a ha t).val = Units.map j.toMonoidHom t := rfl

omit [TopologicalSpace T] [IsModuleTopology F T] [Algebra.IsCentral F A] [IsSimpleRing A] in
/-- A field element has a closed embedded orbit in any finite algebra into which
the field embeds, since its minimal polynomial is separable. -/
theorem isClosedEmbedding_orbitalPoint_algHom (j : T →ₐ[F] A) (a : T) :
    IsClosedEmbedding (orbitalPoint (j a)) := by
  let : IsOpenUnits A :=
    ⟨BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)⟩
  exact isClosedEmbedding_orbitalPoint_of_separable (F := F) (A := A) (minpoly F a)
    (IsSeparable.of_integral F a) (j a)
    (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])

end Centralizer

section Measure

variable {F T A : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [Field T] [Algebra F T] [FiniteDimensional F T] [TopologicalSpace T]
  [IsModuleTopology F T] [MeasurableSpace Tˣ] [BorelSpace Tˣ]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [T2Space A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The reduced-trace Haar measure and the torus Haar measure give a compatible
quotient measure on a generator's orbit, with absolute convergence of all tests. -/
theorem exists_compatible_ellipticOrbitalMeasure
    (hdim : Module.finrank F A = Module.finrank F T ^ 2)
    (j : T →ₐ[F] A) (a : T) (ha : Algebra.adjoin F {a} = ⊤)
    (ψ : UnitaryAdditiveCharacter F) (μT : Measure Tˣ) [μT.IsHaarMeasure] :
    let H := conjugationCentralizer (j a)
    ∃ (μH : Measure H) (_ : μH.IsHaarMeasure) (_ : μH.IsMulRightInvariant)
      (ν : Measure (LeftQuotient H)),
      IsCompatible H (reducedTraceUnitHaar F A ψ) μH ν ∧
      μH.map Subtype.val = μT.map (Units.map j.toMonoidHom) ∧
      OrbitalIntegralConverges (j a) ν := by
  let : IsTopologicalRing T := IsModuleTopology.isTopologicalRing F T
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  let : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  let H := conjugationCentralizer (j a)
  have hH : IsClosed (H : Set Aˣ) := isClosed_conjugationCentralizer (j a)
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set Aˣ))
  let e := maximalSubfieldUnitCentralizer hdim j a ha
  let μH := μT.map e
  let : μH.IsHaarMeasure := e.isHaarMeasure_map μT
  let : μH.IsMulRightInvariant := isMulRightInvariant_map e μT
  let μG := reducedTraceUnitHaar F A ψ
  let : μG.IsHaarMeasure := reducedTraceUnitHaar_isHaarMeasure F A ψ
  let : μG.IsMulRightInvariant := reducedTraceUnitHaar_isMulRightInvariant F A ψ
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH μG μH
  refine ⟨μH, inferInstance, inferInstance, ν, hν, ?_, ?_⟩
  · exact Measure.map_map measurable_subtype_coe e.continuous.measurable
  · let := hν.regular
    intro f
    have hj := isClosedEmbedding_orbitalPoint_algHom j a
    have heq : orbitalIntegrand (j a) f = (f : A → ℂ) ∘ orbitalPoint (j a) := by
      funext q
      induction q using Quotient.inductionOn with
      | h g => rfl
    rw [heq]
    exact (f.continuous.comp hj.continuous).integrable_of_hasCompactSupport (μ := ν)
      (f.hasCompactSupport.comp_isClosedEmbedding hj)

end Measure

section Dilation

variable {F A : Type u} [Field F] [Ring A] [Algebra F A]

/-- Invertible central scaling leaves the unit centralizer unchanged. -/
theorem conjugationCentralizer_units_smul (t : Fˣ) (x : A) :
    conjugationCentralizer x = conjugationCentralizer (t • x) := by
  ext u
  rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff]
  simp only [Units.smul_def, mul_smul_comm, smul_mul_assoc]
  exact (smul_right_injective A (Units.ne_zero t)).eq_iff.symm

variable [TopologicalSpace A] [IsTopologicalRing A] [ContinuousConstSMul F A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The orbit of the scaled point uses the transported quotient measure.
Its distribution is the original orbit's distribution applied to the dilated test. -/
theorem exists_compatible_ellipticOrbitalMeasure_units_smul
    (x : A) (t : Fˣ) (μG : Measure Aˣ)
    (μH : Measure (conjugationCentralizer x)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer x)))
    (hν : IsCompatible (conjugationCentralizer x) μG μH ν)
    (h : OrbitalIntegralConverges x ν) :
    let H' := conjugationCentralizer (t • x)
    ∃ (μH' : Measure H') (_ : μH'.IsHaarMeasure) (_ : μH'.IsMulRightInvariant)
      (ν' : Measure (LeftQuotient H')),
      IsCompatible H' μG μH' ν' ∧ μH'.map Subtype.val = μH.map Subtype.val ∧
      ∃ h' : OrbitalIntegralConverges (t • x) ν', ∀ f : SchwartzBruhat A,
        orbitalDistribution (t • x) ν' h' f = orbitalDistribution x ν h (scalarDilation t⁻¹ f) := by
  let eH := BaseChange.subgroupContinuousMulEquivOfEq (conjugationCentralizer_units_smul t x)
  let eQ := BaseChange.leftQuotientEquivOfEq (conjugationCentralizer_units_smul t x)
  let μH' := μH.map eH
  let ν' := ν.map eQ
  let : μH'.IsHaarMeasure := eH.isHaarMeasure_map μH
  let : μH'.IsMulRightInvariant := isMulRightInvariant_map eH μH
  have heq (f : SchwartzBruhat A) :
      orbitalIntegrand (t • x) f ∘ eQ = orbitalIntegrand x (scalarDilation t⁻¹ f) := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change f ((g⁻¹ : Aˣ).val * (t • x) * g.val) =
        scalarDilation t⁻¹ f ((g⁻¹ : Aˣ).val * x * g.val)
      simp only [scalarDilation_apply, inv_inv, Units.smul_def, mul_smul_comm, smul_mul_assoc]
  have h' : OrbitalIntegralConverges (t • x) ν' := by
    intro f
    rw [show ν' = ν.map eQ.toMeasurableEquiv from rfl, integrable_map_equiv]
    change Integrable (orbitalIntegrand (t • x) f ∘ eQ) ν
    rw [heq]
    exact h _
  refine ⟨μH', inferInstance, inferInstance, ν', BaseChange.isCompatible_of_eq
    (conjugationCentralizer_units_smul t x) μG μH ν hν, ?_, h', ?_⟩
  · exact Measure.map_map measurable_subtype_coe eH.continuous.measurable
  · intro f
    rw [orbitalDistribution_apply, orbitalDistribution_apply]
    exact (integral_map_equiv eQ.toMeasurableEquiv _).trans (congrArg (∫ q, · q ∂ν) (heq f))

end Dilation

end Langlands.HarmonicAnalysis.UnitConjugation
