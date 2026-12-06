import Langlands.Analysis.Local.QuotientMass
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Langlands.HarmonicAnalysis.Distribution.FiniteOrbitSpanning
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugacyOrbitTopology
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentInvariantSpanStatement
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalConvergenceStatement
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitFiniteness
import Langlands.Topology.LocallyProfiniteProof

/-! # Invariant spanning from convergent nilpotent orbital measures -/

noncomputable section

open MeasureTheory Set Topology

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Hecke.TestFunction QuotientIntegration

universe u v

variable {F : Type u} {A : Type v} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]

variable [Field F] [TopologicalSpace F] [Algebra F A] [FiniteDimensional F A]

omit [TopologicalSpace F] in
include F in
theorem isClosed_nilpotentCone [T2Space A] :
    IsClosed {X : A | IsNilpotent X} := by
  have hcone : {X : A | IsNilpotent X} = {X : A | X ^ Module.finrank F A = 0} := by
    ext X
    constructor
    · rintro ⟨n, hn⟩
      let T := Algebra.lmul F A X
      have hnT : T ^ n = 0 := by rw [← map_pow, hn, map_zero]
      have hT : (T ^ Module.finrank F A) 1 = 0 :=
        Module.End.ker_pow_le_ker_pow_finrank T n (show (T ^ n) 1 = 0 by simp [hnT])
      change (Algebra.lmul F A X ^ Module.finrank F A) 1 = 0 at hT
      rw [← map_pow] at hT
      change X ^ Module.finrank F A * 1 = 0 at hT
      change X ^ Module.finrank F A = 0
      simpa only [mul_one] using hT
    · intro h
      exact ⟨Module.finrank F A, h⟩
  rw [hcone]
  exact isClosed_eq (continuous_pow _) continuous_const

/-- The image of an open quotient set belongs to the support of the orbital distribution
obtained by restricting a convergent compatible measure to that set. -/
theorem image_conjugationOrbitHomeomorph_subset_support_orbitalDistribution_restrict
    [IsTopologicalDivisionRing F] [T1Space F] [IsModuleTopology F A]
    [T2Space A] [LocallyCompactSpace A]
    [TotallyDisconnectedSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (N : A) [MeasurableSpace (LeftQuotient (conjugationCentralizer N))]
    [BorelSpace (LeftQuotient (conjugationCentralizer N))]
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer N)) [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer N)))
    (hν : IsCompatible (conjugationCentralizer N) μG μH ν)
    (hconv : OrbitalIntegralConverges N ν) {S : Set (LeftQuotient (conjugationCentralizer N))}
    (hS : IsOpen S) :
    (fun q => (conjugationOrbitHomeomorph F N q : A)) '' S ⊆
      Distribution.support (orbitalDistribution N (ν.restrict S) (fun f => (hconv f).restrict)) := by
  rintro x ⟨q, hqS, rfl⟩
  by_contra hxs
  let R := orbitalDistribution N (ν.restrict S) (fun f => (hconv f).restrict)
  obtain ⟨K, hKc, hK, hxK, hKsub⟩ :=
    exists_compact_clopen ((Distribution.isClosed_support R).isOpen_compl.mem_nhds hxs)
  let f := characteristic hK hKc
  have hzero : R f = 0 := Distribution.mem_supportedOn_support R f fun y hy =>
    indicator_of_notMem (fun hyK => hKsub hyK hy) _
  let e := conjugationOrbitHomeomorph F N
  let V := (fun q => (e q : A)) ⁻¹' K
  have hVo : IsOpen V := hK.isOpen.preimage (continuous_subtype_val.comp e.continuous)
  have hf : orbitalIntegrand N f = V.indicator (fun _ => (1 : ℂ)) := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [orbitalIntegrand_mk, characteristic_apply]
      have he : (e (leftQuotientMap (conjugationCentralizer N) g) : A) =
          ((g⁻¹ : Aˣ) : A) * N * (g : A) := by
        simpa only [conjugationHomeomorph_apply, inv_inv] using
          conjugationOrbitHomeomorph_mk F N g
      change _ = V.indicator (fun _ => (1 : ℂ)) (leftQuotientMap (conjugationCentralizer N) g)
      rw [← he]
      exact (indicator_comp_right (s := K)
        (fun q : LeftQuotient (conjugationCentralizer N) => (e q : A))
        (g := fun _ : A => (1 : ℂ)) (x := leftQuotientMap (conjugationCentralizer N) g)).symm
  have hi := (hconv f).restrict (s := S)
  rw [hf, integrable_indicator_iff hVo.measurableSet, integrableOn_const_iff] at hi
  have hfin : (ν.restrict S) V < ⊤ := hi.resolve_left (by simp)
  let : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  have hpos : 0 < (ν.restrict S) V := by
    rw [Measure.restrict_apply hVo.measurableSet]
    exact (hVo.inter hS).measure_pos ν ⟨q, hxK, hqS⟩
  have hmass : (ν.restrict S).real V ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hfin.ne⟩
  apply hmass
  change (∫ q, orbitalIntegrand N f q ∂ν.restrict S) = 0 at hzero
  rw [hf, integral_indicator_const _ hVo.measurableSet,
    Complex.real_smul, mul_one] at hzero
  exact_mod_cast hzero

/-- Every orbit point is in the support of a convergent compatible orbital distribution. -/
theorem conjugationOrbit_subset_support_orbitalDistribution
    [IsTopologicalDivisionRing F] [T1Space F] [IsModuleTopology F A]
    [T2Space A] [LocallyCompactSpace A]
    [TotallyDisconnectedSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (N : A) [MeasurableSpace (LeftQuotient (conjugationCentralizer N))]
    [BorelSpace (LeftQuotient (conjugationCentralizer N))]
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer N)) [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer N)))
    (hν : IsCompatible (conjugationCentralizer N) μG μH ν)
    (hconv : OrbitalIntegralConverges N ν) :
    conjugationSaturation {N} ⊆ Distribution.support (orbitalDistribution N ν hconv) := by
  intro x hx
  have h := image_conjugationOrbitHomeomorph_subset_support_orbitalDistribution_restrict
    (F := F) N μG μH ν hν hconv isOpen_univ
    (show x ∈ (fun q => (conjugationOrbitHomeomorph F N q : A)) '' univ from
      ⟨(conjugationOrbitHomeomorph F N).symm ⟨x, hx⟩, mem_univ _, by simp⟩)
  simpa only [Measure.restrict_univ] using h

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsModuleTopology F A]
  [IsSemisimpleRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

include F in
/-- Given the convergent orbital measures, closed finite-orbit spanning gives both
finite-dimensionality and the required containment in the span of nilpotent orbital
distributions. -/
theorem nilpotentInvariantSpan_of_convergentOrbitalMeasures
    (hN : HasConvergentNilpotentOrbitalMeasures A) :
    FiniteDimensional ℂ (invariantSupportedIn {X : A | IsNilpotent X}) ∧
      invariantSupportedIn {X : A | IsNilpotent X} ≤ Submodule.span ℂ (nilpotentOrbitals A) := by
  classical
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : T2Space Aˣ := hval.isEmbedding.t2Space
  let : LocallyCompactSpace Aˣ := hval.locallyCompactSpace
  let : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  let : TotallyDisconnectedSpace Aˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : NonarchimedeanGroup Aˣ := ⟨fun U hU => by
    obtain ⟨J, _, hJ⟩ :=
      ((Langlands.Topology.LocallyProfiniteProof.vanDantzig Aˣ).mp
        Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨J, hJ⟩⟩
  let : TopologicalSpace (ConjAct Aˣ) := inferInstanceAs (TopologicalSpace Aˣ)
  let : LocallyCompactSpace (ConjAct Aˣ) := inferInstanceAs (LocallyCompactSpace Aˣ)
  let : SigmaCompactSpace (ConjAct Aˣ) := inferInstanceAs (SigmaCompactSpace Aˣ)
  let : NonarchimedeanGroup (ConjAct Aˣ) := inferInstanceAs (NonarchimedeanGroup Aˣ)
  let : ContinuousSMul (ConjAct Aˣ) A := ⟨by
    simp only [ConjAct.units_smul_def]
    have hc : Continuous fun p : ConjAct Aˣ × A => ConjAct.ofConjAct p.1 := continuous_fst
    exact ((Units.continuous_val.comp hc).mul continuous_snd).mul
      (Units.continuous_val.comp hc.inv)⟩
  have horbit (x : A) : MulAction.orbit (ConjAct Aˣ) x = conjugationSaturation {x} := by
    ext y
    rw [MulAction.mem_orbit_iff, mem_conjugationSaturation_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨ConjAct.ofConjAct g, x, rfl, conjugationHomeomorph_eq_smul _ _⟩
    · rintro ⟨g, a, ha, h⟩
      rw [mem_singleton_iff] at ha
      subst a
      exact ⟨ConjAct.toConjAct g, (conjugationHomeomorph_eq_smul _ _).symm.trans h⟩
  have hhomeo (g : ConjAct Aˣ) :
      (Homeomorph.smul g : A ≃ₜ A) = conjugationHomeomorph (ConjAct.ofConjAct g) := by
    ext x
    exact (conjugationHomeomorph_eq_smul _ _).symm
  let Z : Set A := {X | IsNilpotent X}
  have hZ : IsClosed Z := isClosed_nilpotentCone (F := F)
  have hsat : conjugationSaturation Z = Z := by
    refine Subset.antisymm (fun Y hY => ?_) (subset_conjugationSaturation Z)
    obtain ⟨g, X, hX, h⟩ := mem_conjugationSaturation_iff.mp hY
    exact isNilpotent_of_mem_conjugationSaturation hX
      (mem_conjugationSaturation_iff.mpr ⟨g, X, rfl, h⟩)
  obtain ⟨s, hsN, hs⟩ := nilpotentOrbitFiniteness A
  have hsZ : Z = ⋃ x ∈ s, MulAction.orbit (ConjAct Aˣ) x := by
    ext y
    simp only [mem_iUnion, horbit]
    constructor
    · intro hy
      obtain ⟨x, hx, g, hg⟩ := hs y hy
      exact ⟨x, hx, mem_conjugationSaturation_iff.mpr ⟨g, x, rfl, hg⟩⟩
    · rintro ⟨x, hx, h⟩
      exact isNilpotent_of_mem_conjugationSaturation (hsN x hx) h
  have hchoose (x : A) (hx : x ∈ s) : ∃ L : Distribution A, L ∈ nilpotentOrbitals A ∧
      L ∈ Distribution.supportedOn (closure (MulAction.orbit (ConjAct Aˣ) x)) ∧
      MulAction.orbit (ConjAct Aˣ) x ⊆ Distribution.support L ∧
      ∀ g : ConjAct Aˣ, Distribution.pushforward (Homeomorph.smul g) L = L := by
    obtain ⟨mQ, bQ, μG, hμG, μH, hμH, hright, ν, hν, hconv⟩ := hN x (hsN x hx)
    have hL := orbitalDistribution_mem_invariantSupportedIn_of_isCompatible x μG μH ν hν hconv
    refine ⟨orbitalDistribution x ν hconv,
      ⟨x, hsN x hx, mQ, bQ, μG, hμG, μH, hμH, hright, ν, hν, hconv, rfl⟩, ?_, ?_, ?_⟩
    · rw [horbit]
      exact hL.2
    · rw [horbit]
      exact conjugationOrbit_subset_support_orbitalDistribution (F := F) x μG μH ν hν hconv
    · intro g
      rw [hhomeo]
      exact hL.1 _
  let L (x : A) : Distribution A := if hx : x ∈ s then (hchoose x hx).choose else 0
  have hL (x : A) (hx : x ∈ s) : L x ∈ nilpotentOrbitals A ∧
      L x ∈ Distribution.supportedOn (closure (MulAction.orbit (ConjAct Aˣ) x)) ∧
      MulAction.orbit (ConjAct Aˣ) x ⊆ Distribution.support (L x) ∧
      ∀ g : ConjAct Aˣ, Distribution.pushforward (Homeomorph.smul g) (L x) = L x := by
    simpa only [L, dite_eq_left hx] using (hchoose x hx).choose_spec
  let W := Submodule.span ℂ (L '' (↑s : Set A))
  have hle : invariantSupportedIn Z ≤ W := by
    intro D hD
    apply Distribution.finiteOrbitDistributionSpanning
      (ConjAct Aˣ) A Z s L hZ hsZ (fun x hx => (hL x hx).2) D
    · have hDs : D ∈ Distribution.supportedOn (closure (conjugationSaturation Z)) := hD.2
      simpa only [hsat, hZ.closure_eq] using hDs
    · intro g
      rw [hhomeo]
      exact hD.1 _
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image L)
  refine ⟨Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle),
    hle.trans (Submodule.span_mono ?_)⟩
  rintro R ⟨x, hx, rfl⟩
  exact (hL x hx).1

end Langlands.HarmonicAnalysis.UnitConjugation

namespace Langlands.HarmonicAnalysis

open UnitConjugation

/-- Convergence of the nilpotent orbital measures implies the spanning assertion of
Harish-Chandra's Lemma 3.3. -/
def LieAlgebraNilpotentInvariantSpanReductionStatement.{u, v} : Prop :=
  LieAlgebraNilpotentOrbitalConvergenceStatement.{u, v} →
    LieAlgebraNilpotentInvariantSpanStatement.{u, v}

theorem lieAlgebraNilpotentInvariantSpanReduction.{u, v} :
    LieAlgebraNilpotentInvariantSpanReductionStatement.{u, v} := by
  intro hConvergence F _ _ _ _ _ A _ _ _ _ _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  exact nilpotentInvariantSpan_of_convergentOrbitalMeasures (F := F) (hConvergence F A)

end Langlands.HarmonicAnalysis
