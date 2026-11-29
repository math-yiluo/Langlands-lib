import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentApproximation
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentInvariantSpanStatement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Invariant distribution vanishing near a fiber -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Set

section Fiber

variable {A B : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  [TopologicalSpace B] [T2Space B]

/-- If a test function annihilates all invariant distributions supported on a fiber of a
continuous invariant map, it annihilates those supported over some open neighborhood of
that fiber's parameter. -/
theorem exists_open_invariantSupportedIn_vanishing
    (χ : A → B) (hχ : Continuous χ) (hχinv : ∀ u : Aˣ, ∀ x, χ (conjugationHomeomorph u x) = χ x)
    (b : B) (f : SchwartzBruhat A)
    (hf : ∀ D ∈ invariantSupportedIn (χ ⁻¹' {b}), D f = 0) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧
      ∀ D ∈ invariantSupportedIn (χ ⁻¹' V), D f = 0 := by
  let S : Submodule ℂ (SchwartzBruhat A) := Submodule.span ℂ
    (Set.range fun p : Aˣ × SchwartzBruhat A =>
      Hecke.TestFunction.pullback (conjugationHomeomorph p.1) p.2 - p.2)
  let hZ : IsClosed (χ ⁻¹' {b}) := isClosed_singleton.preimage hχ
  let W := LinearMap.ker (SchwartzBruhat.restrictClosed hZ)
  have hW (h : SchwartzBruhat A) : h ∈ W ↔ ∀ x ∈ χ ⁻¹' {b}, h x = 0 := by
    change SchwartzBruhat.restrictClosed hZ h = 0 ↔ _
    constructor
    · intro hz x hx
      exact congrArg (fun k : SchwartzBruhat (χ ⁻¹' {b}) => k ⟨x, hx⟩) hz
    · intro hz
      ext x
      exact hz x x.property
  have hS (D : Distribution A) : D ∈ S.dualAnnihilator ↔ IsConjugationInvariant D := by
    rw [isConjugationInvariant_iff]
    constructor
    · intro hD u h
      have hz := (Submodule.mem_dualAnnihilator D).mp hD _
        (Submodule.subset_span (Set.mem_range_self (u, h)))
      exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
    · intro hD
      have hle : S ≤ LinearMap.ker D := by
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨u, h⟩, rfl⟩
        exact LinearMap.mem_ker.mpr (by rw [map_sub, hD, sub_self])
      exact (Submodule.mem_dualAnnihilator D).mpr fun h hh => LinearMap.mem_ker.mp (hle hh)
  have hmem : f ∈ S ⊔ W := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (S ⊔ W) f).mp
    intro D hD
    rw [Submodule.dualAnnihilator_sup_eq] at hD
    apply hf D
    refine ⟨(hS D).mp hD.1, fun h hh => (Submodule.mem_dualAnnihilator D).mp hD.2 h ?_⟩
    exact (hW h).mpr fun x hx => hh x (subset_closure (subset_conjugationSaturation _ hx))
  obtain ⟨g, hg, h, hh, rfl⟩ := Submodule.mem_sup.mp hmem
  let V := (χ '' Function.support h)ᶜ
  refine ⟨V, ((Hecke.TestFunction.isCompact_support h).image hχ).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, hxb⟩
    exact hx ((hW h).mp hh x hxb)
  · intro D hD
    have hg0 := (Submodule.mem_dualAnnihilator D).mp ((hS D).mpr hD.1) g hg
    have hh0 : D h = 0 := by
      apply hD.2
      apply closure_minimal _ (h.locallyConstant.isClosed_fiber 0)
      rintro x hx
      obtain ⟨u, y, hy, rfl⟩ := mem_conjugationSaturation_iff.mp hx
      by_contra hne
      apply hy
      exact ⟨conjugationHomeomorph u y, hne, hχinv u y⟩
    rw [map_add, hg0, hh0, add_zero]

end Fiber

section Nilpotent

variable {F A : Type*} [NontriviallyNormedField F] [CompleteSpace F] [NormedRing A]
  [NormedAlgebra F A] [FiniteDimensional F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- Assuming the nilpotent orbital span, any finite family of tests annihilating the
nilpotent orbitals annihilates all invariant distributions supported over a common
neighborhood of zero in left-regular characteristic coefficients. -/
theorem exists_open_leftRegularCoefficients_vanishing_of_nilpotentOrbitals
    (hSpan : invariantSupportedIn {x : A | IsNilpotent x} ≤ Submodule.span ℂ (nilpotentOrbitals A))
    {ι : Type*} [Finite ι] (f : ι → SchwartzBruhat A)
    (hf : ∀ D ∈ nilpotentOrbitals A, ∀ i, D (f i) = 0) :
    ∃ V : Set (Fin (Module.finrank F A) → F), IsOpen V ∧ 0 ∈ V ∧
      ∀ D ∈ invariantSupportedIn (leftRegularCoefficients F ⁻¹' V), ∀ i, D (f i) = 0 := by
  have hFiber : leftRegularCoefficients F ⁻¹' {(0 : Fin (Module.finrank F A) → F)} =
      {x : A | IsNilpotent x} := by
    ext x
    exact leftRegularCoefficients_eq_zero_iff x
  have hzero (i : ι) (D : Distribution A)
      (hD : D ∈ invariantSupportedIn (leftRegularCoefficients F ⁻¹'
        {(0 : Fin (Module.finrank F A) → F)})) : D (f i) = 0 := by
    rw [hFiber] at hD
    let eval : Distribution A →ₗ[ℂ] ℂ := Module.Dual.eval ℂ (SchwartzBruhat A) (f i)
    have hker : Submodule.span ℂ (nilpotentOrbitals A) ≤ LinearMap.ker eval :=
      Submodule.span_le.mpr fun E hE => LinearMap.mem_ker.mpr (hf E hE i)
    exact LinearMap.mem_ker.mp (hker (hSpan hD))
  choose V hV h0 hvanish using fun i =>
    exists_open_invariantSupportedIn_vanishing (leftRegularCoefficients F)
      continuous_leftRegularCoefficients leftRegularCoefficients_conjugation 0 (f i) (hzero i)
  refine ⟨⋂ i, V i, isOpen_iInter_of_finite hV, Set.mem_iInter.mpr h0, ?_⟩
  intro D hD i
  exact hvanish i D
    (invariantSupportedIn_mono (Set.preimage_mono (Set.iInter_subset V i)) hD)

end Nilpotent

end Langlands.HarmonicAnalysis.UnitConjugation
