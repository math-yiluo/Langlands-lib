import Langlands.HarmonicAnalysis.UnitConjugation.DensityOffCentralNilpotentStatement
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityReduction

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

private def orbitDifferences : Submodule ℂ (SchwartzBruhat V) :=
  Submodule.span ℂ (Set.range fun p : Aˣ × SchwartzBruhat V =>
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
private theorem eq_zero_on_orbitDifferences {S : Distribution V}
    (hS : S ∈ centerOrthogonalInvariant F A) {β : SchwartzBruhat V}
    (hβ : β ∈ orbitDifferences (F := F) (A := A)) : S β = 0 := by
  apply LinearMap.mem_ker.mp
  apply show orbitDifferences (F := F) (A := A) ≤ LinearMap.ker S from ?_
  · exact hβ
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, γ⟩, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub, hS u γ, sub_self])

omit [TopologicalSpace F] [CharZero F]
  [FiniteDimensional F A] [IsSemisimpleRing A] [IsModuleTopology F A] [T2Space A] in
private theorem exists_sub_mem_orbitDifferences {β : SchwartzBruhat V}
    (hβ : ∀ S ∈ centerOrthogonalNilpotentInvariant F A, S β = 0) :
    ∃ γ ∈ testsVanishingOnNilpotents (F := F) (A := A),
      β - γ ∈ orbitDifferences (F := F) (A := A) := by
  let D := orbitDifferences (F := F) (A := A)
  let K := testsVanishingOnNilpotents (F := F) (A := A)
  have h : β ∈ D ⊔ K := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (D ⊔ K) β).mp
    intro S hS
    have hzero := (Submodule.mem_dualAnnihilator S).mp hS
    apply hβ S
    refine ⟨?_, ?_⟩
    · intro u δ
      have hdiff : Hecke.TestFunction.pullback (centerOrthogonalConj u) δ - δ ∈ D :=
        Submodule.subset_span ⟨(u, δ), rfl⟩
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact hzero _ ((le_sup_left : D ≤ D ⊔ K) hdiff)
    · intro δ hδ
      apply hzero _ ((le_sup_right : K ≤ D ⊔ K) ?_)
      exact fun Y hY => hδ Y (subset_closure hY)
  obtain ⟨d, hd, γ, hγ, rfl⟩ := Submodule.mem_sup.mp h
  exact ⟨γ, hγ, by rwa [add_sub_cancel_right]⟩

private theorem fiberSupported_comp {S : Distribution V}
    (hS : S ∈ centerOrthogonalNilpotentInvariant F A) (z : Z) :
    S.comp ((restrictCenterOrthogonal (F := F)).comp (translateTest (z : A)).toLinearMap) ∈
      invariantSupportedIn {X : A | IsNilpotent (X - (z : A))} := by
  apply (mem_invariantSupportedIn_iff _ _).mpr
  refine ⟨?_, ?_⟩
  · rw [isConjugationInvariant_iff]
    intro u f
    change S (restrictCenterOrthogonal (translateTest (z : A) _)) =
      S (restrictCenterOrthogonal (translateTest (z : A) f))
    rw [RegularOrbitalDensityReduction.translateTest_pullback_conjugation (show
      (z : A) ∈ Subalgebra.center F A from z.property), restrict_pullback_conjugation]
    exact hS.1 u _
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

/-- If all invariant distributions supported on each central translate of the nilpotent cone
annihilate `f`, then `f` has the same values on invariant distributions as a test function
vanishing on all of those translates. -/
theorem exists_test_vanishing_on_central_nilpotents {f : SchwartzBruhat A}
    (hf : ∀ z ∈ Subalgebra.center F A,
      ∀ S ∈ invariantSupportedIn {X : A | IsNilpotent (X - z)}, S f = 0) :
    ∃ g : SchwartzBruhat A,
      (∀ z ∈ Subalgebra.center F A, ∀ X : A, IsNilpotent (X - z) → g X = 0) ∧
      ∀ T : Distribution A, IsConjugationInvariant T → T f = T g := by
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
      β (r i) - γ ∈ orbitDifferences (F := F) (A := A) := by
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
      (comp_extendTest_mem_centerOrthogonalInvariant hT (α i)) (hdiff i)
    exact sub_eq_zero.mp (by simpa only [LinearMap.comp_apply, map_sub] using hi)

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
