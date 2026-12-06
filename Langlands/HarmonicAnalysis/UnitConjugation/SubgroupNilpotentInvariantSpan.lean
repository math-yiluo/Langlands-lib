import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentInvariantSpanReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalDistribution
import Mathlib.GroupTheory.Index

/-! # Invariant distributions supported on nilpotents for open finite-index subgroups -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory Module QuotientIntegration Set UnitConjugation

universe u v

/-- Subgroup orbital distributions of nilpotents, for all compatible convergent measures. -/
def subgroupNilpotentOrbitals {A : Type v} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ] (Γ : Subgroup Aˣ) : Set (Distribution A) :=
  {R | ∃ N : A, IsNilpotent N ∧
    ∃ (_ : MeasurableSpace (LeftQuotient (conjugationCentralizer N)))
      (_ : BorelSpace (LeftQuotient (conjugationCentralizer N)))
      (μG : Measure Aˣ) (_ : μG.IsHaarMeasure)
      (μH : Measure (conjugationCentralizer N)) (_ : μH.IsHaarMeasure)
      (_ : μH.IsMulRightInvariant)
      (ν : Measure (LeftQuotient (conjugationCentralizer N)))
      (_ : IsCompatible (conjugationCentralizer N) μG μH ν)
      (hconv : OrbitalIntegralConverges N ν), R = subgroupOrbitalDistribution N Γ ν hconv}

private theorem isNilpotent_conjugationHomeomorph {A : Type v} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] {X : A} (hX : IsNilpotent X) (g : Aˣ) :
    IsNilpotent (conjugationHomeomorph g X) :=
  isNilpotent_of_mem_conjugationSaturation hX (mem_conjugationSaturation_iff.mpr ⟨g, X, rfl, rfl⟩)

private theorem exists_subgroup_nilpotent_representatives {A : Type v}
    [Ring A] [IsSemisimpleRing A] [IsArtinianRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (Γ : Subgroup Aˣ) [Γ.Normal] [Γ.FiniteIndex] :
    ∃ s : Finset A, (∀ x ∈ s, IsNilpotent x) ∧
      {x : A | IsNilpotent x} = ⋃ x ∈ s, range (fun g : Γ => conjugationHomeomorph (g : Aˣ) x) := by
  classical
  let : Fintype (Aˣ ⧸ Γ) := Fintype.ofFinite _
  obtain ⟨s, hsN, hs⟩ := nilpotentOrbitFiniteness A
  let reps := s.product (Finset.univ : Finset (Aˣ ⧸ Γ))
  let rep (p : A × (Aˣ ⧸ Γ)) := conjugationHomeomorph p.2.out p.1
  have hN (y : A) (hy : y ∈ reps.image rep) : IsNilpotent y := by
    obtain ⟨⟨x, q⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    exact isNilpotent_conjugationHomeomorph (hsN x (Finset.mem_product.mp hp).1) q.out
  refine ⟨reps.image rep, hN, ?_⟩
  ext y
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hy
    obtain ⟨x, hx, g, hg⟩ := hs y hy
    let q : Aˣ ⧸ Γ := QuotientGroup.mk g
    have hq : (QuotientGroup.mk q.out : Aˣ ⧸ Γ) = q := Quotient.out_eq q
    have hmem : g * q.out⁻¹ ∈ Γ := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' Γ (g * q.out⁻¹) = 1
      rw [map_mul, map_inv]
      change q * (QuotientGroup.mk q.out)⁻¹ = 1
      rw [hq, mul_inv_cancel]
    refine ⟨rep (x, q), Finset.mem_image.mpr ⟨(x, q), Finset.mem_product.mpr ⟨hx, by simp⟩, rfl⟩,
      ⟨⟨g * q.out⁻¹, hmem⟩, ?_⟩⟩
    change conjugationHomeomorph (g * q.out⁻¹) (conjugationHomeomorph q.out x) = y
    rw [← conjugationHomeomorph_mul, inv_mul_cancel_right]
    exact hg
  · rintro ⟨x, hx, g, rfl⟩
    exact isNilpotent_conjugationHomeomorph (hN x hx) g

/-- Convergent nilpotent orbital measures span subgroup-invariant distributions on the
nilpotent cone when restricted to the subgroup orbits. -/
theorem subgroupNilpotentInvariantSpan_of_convergentOrbitalMeasures
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ] (Γ : Subgroup Aˣ) [Γ.Normal] [Γ.FiniteIndex]
    (hΓ : IsOpen (Γ : Set Aˣ)) (hN : HasConvergentNilpotentOrbitalMeasures A) :
    FiniteDimensional ℂ (subgroupInvariantSupportedIn Γ {X : A | IsNilpotent X}) ∧
      subgroupInvariantSupportedIn Γ {X : A | IsNilpotent X} ≤
        Submodule.span ℂ (subgroupNilpotentOrbitals Γ) := by
  classical
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : TopologicalSpace (ConjAct Aˣ) := inferInstanceAs (TopologicalSpace Aˣ)
  let : IsTopologicalGroup (ConjAct Aˣ) := inferInstanceAs (IsTopologicalGroup Aˣ)
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : T2Space (ConjAct Aˣ) := hval.isEmbedding.t2Space
  let : LocallyCompactSpace (ConjAct Aˣ) := hval.locallyCompactSpace
  let : SecondCountableTopology (ConjAct Aˣ) := hval.isEmbedding.secondCountableTopology
  let : TotallyDisconnectedSpace (ConjAct Aˣ) := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : ContinuousSMul (ConjAct Aˣ) A := ⟨by
    simp only [ConjAct.units_smul_def]
    have hc : Continuous fun p : ConjAct Aˣ × A => ConjAct.ofConjAct p.1 := continuous_fst
    exact ((Units.continuous_val.comp hc).mul continuous_snd).mul
      (Units.continuous_val.comp hc.inv)⟩
  let Δ := Γ.comap (ConjAct.ofConjAct : ConjAct Aˣ ≃* Aˣ).toMonoidHom
  let : LocallyCompactSpace Δ := (show IsOpen (Δ : Set (ConjAct Aˣ)) from hΓ).locallyCompactSpace
  let : SecondCountableTopology Δ := _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : NonarchimedeanGroup Δ := ⟨fun U hU => by
    obtain ⟨J, _, hJ⟩ :=
      ((Langlands.Topology.LocallyProfiniteProof.vanDantzig Δ).mp
        Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨J, hJ⟩⟩
  have hhomeo (g : Δ) :
      (Homeomorph.smul g : A ≃ₜ A) = conjugationHomeomorph (ConjAct.ofConjAct g.val) := by
    ext x
    exact (conjugationHomeomorph_eq_smul _ _).symm
  have horbit (x : A) : MulAction.orbit Δ x = range (fun g : Γ => conjugationHomeomorph (g : Aˣ) x) := by
    ext y
    rw [MulAction.mem_orbit_iff, mem_range]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨_, g.property⟩, congrArg (fun e : A ≃ₜ A => e x) (hhomeo g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨ConjAct.toConjAct g.val, g.property⟩, (conjugationHomeomorph_eq_smul _ _).symm⟩
  let Z : Set A := {X | IsNilpotent X}
  have hZ : IsClosed Z := isClosed_nilpotentCone (F := F)
  have hsat : conjugationSaturation Z = Z := by
    refine Subset.antisymm ?_ (subset_conjugationSaturation Z)
    intro y hy
    obtain ⟨g, x, hx, rfl⟩ := mem_conjugationSaturation_iff.mp hy
    exact isNilpotent_conjugationHomeomorph hx g
  obtain ⟨s, hsN, hs⟩ := exists_subgroup_nilpotent_representatives Γ
  have hsZ : Z = ⋃ x ∈ s, MulAction.orbit Δ x := by simpa only [horbit] using hs
  have hchoose (x : A) (hx : x ∈ s) :
      ∃ L : Distribution A, L ∈ subgroupNilpotentOrbitals Γ ∧
        L ∈ Distribution.supportedOn (closure (MulAction.orbit Δ x)) ∧
        MulAction.orbit Δ x ⊆ Distribution.support L ∧
        ∀ g : Δ, Distribution.pushforward (Homeomorph.smul g) L = L := by
    obtain ⟨mQ, bQ, μG, hμG, μH, hμH, hright, ν, hν, hconv⟩ := hN x (hsN x hx)
    let L := subgroupOrbitalDistribution x Γ ν hconv
    refine ⟨L, ⟨x, hsN x hx, mQ, bQ, μG, hμG, μH, hμH, hright, ν, hν, hconv, rfl⟩, ?_, ?_, ?_⟩
    · rw [horbit]
      exact subgroupOrbitalDistribution_mem_supportedOn x Γ ν hconv
    · rw [horbit]
      rintro y ⟨g, rfl⟩
      apply image_conjugationOrbitHomeomorph_subset_support_orbitalDistribution_restrict
        (F := F) x μG μH ν hν hconv (isClopen_subgroupOrbitCell _ Γ hΓ).2
      refine ⟨leftQuotientMap _ g.val⁻¹, ⟨g.val⁻¹, Γ.inv_mem g.property, rfl⟩, ?_⟩
      change (conjugationOrbitHomeomorph F x (leftQuotientMap _ g.val⁻¹) : A) =
        conjugationHomeomorph g.val x
      rw [conjugationOrbitHomeomorph_mk, inv_inv]
    · intro g
      rw [hhomeo]
      exact subgroupOrbitalDistribution_isSubgroupConjugationInvariant x Γ hΓ ν hconv
        (fun u _ => hν.right_invariant u) _ g.property
  let L (x : A) : Distribution A := if hx : x ∈ s then (hchoose x hx).choose else 0
  have hL (x : A) (hx : x ∈ s) :
      L x ∈ subgroupNilpotentOrbitals Γ ∧
        L x ∈ Distribution.supportedOn (closure (MulAction.orbit Δ x)) ∧
        MulAction.orbit Δ x ⊆ Distribution.support (L x) ∧
        ∀ g : Δ, Distribution.pushforward (Homeomorph.smul g) (L x) = L x := by
    simpa only [L, dite_eq_left hx] using (hchoose x hx).choose_spec
  let W := Submodule.span ℂ (L '' (s : Set A))
  have hle : subgroupInvariantSupportedIn Γ Z ≤ W := by
    intro D hD
    apply Distribution.finiteOrbitDistributionSpanning Δ A Z s L hZ hsZ (fun x hx => (hL x hx).2) D
    · have hDs : D ∈ Distribution.supportedOn (closure (conjugationSaturation Z)) := hD.2
      simpa only [hsat, hZ.closure_eq] using hDs
    · intro g
      rw [hhomeo]
      exact hD.1 _ g.property
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image L)
  refine ⟨Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle),
    hle.trans (Submodule.span_mono ?_)⟩
  rintro R ⟨x, hx, rfl⟩
  exact (hL x hx).1

/-- Nilpotent orbital convergence implies the nilpotent spanning assertion for all
open finite-index normal subgroups of units. -/
def LieAlgebraSubgroupNilpotentInvariantSpanStatement : Prop :=
  LieAlgebraNilpotentOrbitalConvergenceStatement.{u, v} →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
      [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
      haveI := IsModuleTopology.isTopologicalRing F A
      ∀ (Γ : Subgroup Aˣ) [Γ.Normal] [Γ.FiniteIndex], IsOpen (Γ : Set Aˣ) →
        FiniteDimensional ℂ (subgroupInvariantSupportedIn Γ {X : A | IsNilpotent X}) ∧
          subgroupInvariantSupportedIn Γ {X : A | IsNilpotent X} ≤
            Submodule.span ℂ (subgroupNilpotentOrbitals Γ)

theorem lieAlgebraSubgroupNilpotentInvariantSpan :
    LieAlgebraSubgroupNilpotentInvariantSpanStatement.{u, v} := by
  intro hConv F _ _ _ _ _ A _ _ _ _ _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  intro Γ _ _ hΓ
  exact subgroupNilpotentInvariantSpan_of_convergentOrbitalMeasures F Γ hΓ (hConv F A)

end Langlands.HarmonicAnalysis
