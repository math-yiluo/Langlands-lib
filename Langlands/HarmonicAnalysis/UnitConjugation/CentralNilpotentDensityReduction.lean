import Langlands.HarmonicAnalysis.UnitConjugation.DensityOffCentralNilpotentStatement
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution

/-! # Removing the central translates of the nilpotent cone in test-function coinvariants -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open Module MeasureTheory UnitConjugation QuotientIntegration Set

universe u v

section Coinvariants

variable {F : Type u} [Field F] [TopologicalSpace F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A] [T2Space A]

local notation "V" => centerOrthogonal F A
local notation "Z" => centerSubmodule F A

/-- Distributions on the trace complement invariant under the subgroup of units `Γ`. -/
def centerOrthogonalSubgroupInvariant (Γ : Subgroup Aˣ) : Submodule ℂ (Distribution V) where
  carrier := {S | ∀ u ∈ Γ, ∀ β : SchwartzBruhat V,
    S (Hecke.TestFunction.pullback (centerOrthogonalConj u) β) = S β}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hS hS' u hu β => by
    rw [LinearMap.add_apply, LinearMap.add_apply, hS u hu β, hS' u hu β]
  smul_mem' := fun c S hS u hu β => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hS u hu β]

/-- Subgroup-invariant distributions on the trace complement supported on the nilpotent cone. -/
def centerOrthogonalSubgroupNilpotentInvariant (Γ : Subgroup Aˣ) : Submodule ℂ (Distribution V) :=
  centerOrthogonalSubgroupInvariant (F := F) Γ ⊓
    Distribution.supportedOn {Y : V | (Y : A) ∈ closure {X : A | IsNilpotent X}}

theorem isSubgroupConjugationInvariant_comp_restrict {Γ : Subgroup Aˣ} {S : Distribution V}
    (hS : S ∈ centerOrthogonalSubgroupInvariant (F := F) Γ) :
    IsSubgroupConjugationInvariant Γ (S.comp restrictCenterOrthogonal) := by
  rw [isSubgroupConjugationInvariant_iff]
  intro u hu f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, restrict_pullback_conjugation]
  exact hS u hu _

omit [T2Space A] in
theorem comp_extendTest_mem_centerOrthogonalSubgroupInvariant {Γ : Subgroup Aˣ}
    {T : Distribution A} (hT : IsSubgroupConjugationInvariant Γ T)
    (α : SchwartzBruhat Z) :
    T.comp (extendTest α) ∈ centerOrthogonalSubgroupInvariant (F := F) Γ := by
  intro u hu β
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extendTest_pullback_conj]
  exact (isSubgroupConjugationInvariant_iff Γ T).1 hT u hu _

private def orbitDifferences (Γ : Subgroup Aˣ) : Submodule ℂ (SchwartzBruhat V) :=
  Submodule.span ℂ (Set.range fun p : Γ × SchwartzBruhat V =>
    Hecke.TestFunction.pullback (centerOrthogonalConj p.1) p.2 - p.2)

private def testsVanishingOnNilpotents : Submodule ℂ (SchwartzBruhat V) where
  carrier := {β | ∀ Y : V, IsNilpotent (Y : A) → β Y = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hβ hγ Y hY => by
    change _ + _ = (0 : ℂ)
    rw [hβ Y hY, hγ Y hY, add_zero]
  smul_mem' := fun a β hβ Y hY => by
    change a • β Y = 0
    rw [hβ Y hY, smul_zero]

omit [TopologicalSpace F] [CharZero F]
  [FiniteDimensional F A] [IsSemisimpleRing A] [IsModuleTopology F A] [T2Space A] in
private theorem eq_zero_on_orbitDifferences {Γ : Subgroup Aˣ} {S : Distribution V}
    (hS : S ∈ centerOrthogonalSubgroupInvariant (F := F) Γ) {β : SchwartzBruhat V}
    (hβ : β ∈ orbitDifferences (F := F) Γ) : S β = 0 := by
  apply LinearMap.mem_ker.mp
  apply show orbitDifferences (F := F) Γ ≤ LinearMap.ker S from ?_
  · exact hβ
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, γ⟩, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub, hS u u.property γ, sub_self])

omit [TopologicalSpace F] [CharZero F]
  [FiniteDimensional F A] [IsSemisimpleRing A] [IsModuleTopology F A] [T2Space A] in
private theorem exists_sub_mem_orbitDifferences {Γ : Subgroup Aˣ} {β : SchwartzBruhat V}
    (hβ : ∀ S ∈ centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ, S β = 0) :
    ∃ γ ∈ testsVanishingOnNilpotents (F := F) (A := A),
      β - γ ∈ orbitDifferences (F := F) Γ := by
  let D := orbitDifferences (F := F) Γ
  let K := testsVanishingOnNilpotents (F := F) (A := A)
  have h : β ∈ D ⊔ K := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (D ⊔ K) β).mp
    intro S hS
    have hzero := (Submodule.mem_dualAnnihilator S).mp hS
    apply hβ S
    refine ⟨?_, ?_⟩
    · intro u hu δ
      have hdiff : Hecke.TestFunction.pullback (centerOrthogonalConj u) δ - δ ∈ D :=
        Submodule.subset_span ⟨(⟨u, hu⟩, δ), rfl⟩
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact hzero _ ((le_sup_left : D ≤ D ⊔ K) hdiff)
    · intro δ hδ
      apply hzero _ ((le_sup_right : K ≤ D ⊔ K) ?_)
      exact fun Y hY => hδ Y (subset_closure hY)
  obtain ⟨d, hd, γ, hγ, rfl⟩ := Submodule.mem_sup.mp h
  exact ⟨γ, hγ, by rwa [add_sub_cancel_right]⟩

private theorem fiberSupported_comp {Γ : Subgroup Aˣ} {S : Distribution V}
    (hS : S ∈ centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ) (z : Z) :
    S.comp ((restrictCenterOrthogonal (F := F)).comp (translateTest (z : A)).toLinearMap) ∈
      subgroupInvariantSupportedIn Γ {X : A | IsNilpotent (X - (z : A))} := by
  apply (mem_subgroupInvariantSupportedIn_iff _ _ _).mpr
  refine ⟨?_, ?_⟩
  · rw [isSubgroupConjugationInvariant_iff]
    intro u hu f
    change S (restrictCenterOrthogonal (translateTest (z : A) _)) =
      S (restrictCenterOrthogonal (translateTest (z : A) f))
    rw [RegularOrbitalDensityReduction.translateTest_pullback_conjugation (show
      (z : A) ∈ Subalgebra.center F A from z.property), restrict_pullback_conjugation]
    exact hS.1 u hu _
  · intro f hf
    apply hS.2
    intro Y hY
    change f ((Y : A) + (z : A)) = 0
    apply hf
    have hs : (fun X : A => X + (z : A)) '' {X : A | IsNilpotent X} ⊆
        conjugationSaturation {X : A | IsNilpotent (X - (z : A))} := by
      rintro _ ⟨X, hX, rfl⟩
      apply subset_conjugationSaturation
      change IsNilpotent (X + (z : A) - (z : A))
      rwa [add_sub_cancel_right]
    exact closure_mono hs
      (image_closure_subset_closure_image (continuous_id.add continuous_const) ⟨Y, hY, rfl⟩)

/-- If all subgroup-invariant distributions supported on each central translate of the nilpotent
cone annihilate `f`, then `f` has the same values on subgroup-invariant distributions as a test function
vanishing on all of those translates. -/
theorem exists_test_vanishing_on_central_nilpotents_of_subgroup {Γ : Subgroup Aˣ}
    {f : SchwartzBruhat A}
    (hf : ∀ z ∈ Subalgebra.center F A,
      ∀ S ∈ subgroupInvariantSupportedIn Γ {X : A | IsNilpotent (X - z)}, S f = 0) :
    ∃ g : SchwartzBruhat A,
      (∀ z ∈ Subalgebra.center F A, ∀ X : A, IsNilpotent (X - z) → g X = 0) ∧
      ∀ T : Distribution A, IsSubgroupConjugationInvariant Γ T → T f = T g := by
  classical
  let e := centerDecomposition F A
  let h := Hecke.TestFunction.pullback e.toHomeomorph f
  let β (z : Z) := restrictCenterOrthogonal (F := F) (translateTest (z : A) f)
  have hβ (z : Z) (Y : V) : h (z, Y) = β z Y := by
    change f ((z : A) + (Y : A)) = f ((Y : A) + (z : A))
    rw [add_comm]
  obtain ⟨n, α, r, hsum⟩ := exists_finite_schwartz_expansion (fun (z : Z) (Y : V) => h (z, Y))
    (SchwartzBruhat.isLocallyConstant_curry h) (SchwartzBruhat.hasCompactSupport_curry h)
  have hex (i : Fin n) : ∃ γ ∈ testsVanishingOnNilpotents (F := F) (A := A),
      β (r i) - γ ∈ orbitDifferences (F := F) Γ := by
    apply exists_sub_mem_orbitDifferences
    intro S hS
    exact hf (r i) (r i).property _ (fiberSupported_comp hS (r i))
  choose γ hγ hdiff using hex
  have hsum' : f = ∑ i, extendTest (α i) (β (r i)) := by
    ext X
    let p := e.symm X
    have hX : h (p.1, p.2) = f X := by
      change f (e p) = f X
      rw [e.apply_symm_apply]
    rw [← hX, hsum p.2 p.1]
    simp only [hβ, Submodule.coe_sum, Finset.sum_apply, extendTest_apply, e, p]
  let g : SchwartzBruhat A := ∑ i, extendTest (α i) (γ i)
  refine ⟨g, ?_, ?_⟩
  · intro z hz X hX
    let z₀ : Z := ⟨z, hz⟩
    let Y : V := ⟨X - z, mem_centerOrthogonal_of_isNilpotent hX⟩
    have hXY : e (z₀, Y) = X := by
      change z + (X - z) = X
      abel
    have hp : e.symm X = (z₀, Y) := e.symm_apply_eq.mpr hXY.symm
    change (∑ i, extendTest (α i) (γ i)) X = 0
    simp only [Submodule.coe_sum, Finset.sum_apply, extendTest_apply]
    change (∑ i, α i (e.symm X).1 * γ i (e.symm X).2) = 0
    rw [hp]
    apply Finset.sum_eq_zero
    intro i _
    rw [show γ i Y = 0 from hγ i Y hX, mul_zero]
  · intro T hT
    rw [hsum', show g = ∑ i, extendTest (α i) (γ i) from rfl, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := eq_zero_on_orbitDifferences
      (comp_extendTest_mem_centerOrthogonalSubgroupInvariant hT (α i)) (hdiff i)
    exact sub_eq_zero.mp (by simpa only [LinearMap.comp_apply, map_sub] using hi)

/-- For the whole unit group, the central nilpotent translates can be removed in the
test-function coinvariants. -/
theorem exists_test_vanishing_on_central_nilpotents {f : SchwartzBruhat A}
    (hf : ∀ z ∈ Subalgebra.center F A,
      ∀ S ∈ invariantSupportedIn {X : A | IsNilpotent (X - z)}, S f = 0) :
    ∃ g : SchwartzBruhat A,
      (∀ z ∈ Subalgebra.center F A, ∀ X : A, IsNilpotent (X - z) → g X = 0) ∧
      ∀ T : Distribution A, IsConjugationInvariant T → T f = T g := by
  obtain ⟨g, hg, heq⟩ :=
    exists_test_vanishing_on_central_nilpotents_of_subgroup (F := F) (Γ := ⊤)
      (fun z hz S hS => hf z hz S (by rwa [← subgroupInvariantSupportedIn_top]))
  exact ⟨g, hg, fun T hT => heq T ((isSubgroupConjugationInvariant_top_iff T).2 hT)⟩

end Coinvariants

/-- Corollary 3.10 implies the central-translate form of Lemma 3.12. -/
def LieAlgebraCentralNilpotentDensityReductionStatement : Prop :=
  LieAlgebraDensityOffCentralNilpotentStatement.{u, v} →
    LieAlgebraCentralNilpotentDensityStatement.{u, v}

theorem lieAlgebraCentralNilpotentDensityReduction :
    LieAlgebraCentralNilpotentDensityReductionStatement.{u, v} := by
  intro hOff F _ _ _ _ _ A _ _ _ _ hIH _ _ _ _ f hf hnil T hT
  let _ : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let _ : T2Space A := t2Space_of_finiteDimensional F A
  obtain ⟨g, hvan, heq⟩ := exists_test_vanishing_on_central_nilpotents (F := F) hnil
  have hg : RegularOrbitalVanishing F A g := by
    intro X hX _ _ μG _ μH _ _ ν hν hconv
    rw [← heq (orbitalDistribution X ν hconv)
      (orbitalDistribution_isConjugationInvariant X ν hν.right_invariant hconv)]
    exact hf X hX μG μH ν hν hconv
  rw [heq T hT]
  exact hOff F A hIH g hg hvan T hT

end Langlands.HarmonicAnalysis
