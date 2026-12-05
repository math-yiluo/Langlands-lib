import Langlands.HarmonicAnalysis.UnitConjugation.HoweFinitenessStatement
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier

/-! # Uniform local equality of Fourier-transformed distributions on a fixed support -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open Filter Function MeasureTheory Set UnitConjugation

universe u v w

private theorem eventually_eq_restriction
    {V : Type v} [AddCommGroup V] [Module ℂ V] {I : Type w} {l : Filter I}
    (W : Submodule ℂ (Module.Dual ℂ V)) [FiniteDimensional ℂ W]
    (T₀ : Module.Dual ℂ V) (h₀ : T₀ ∈ W)
    (T : I → Module.Dual ℂ V) (hT : ∀ᶠ i in l, T i ∈ W)
    (h : ∀ f : V, ∀ᶠ i in l, T i f = T₀ f) : ∀ᶠ i in l, T i = T₀ := by
  classical
  let E (f : V) : Module.Dual ℂ W := (Module.Dual.eval ℂ V f).comp W.subtype
  obtain ⟨J, hJ, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (range E)
  have htests : ∀ᶠ i in l, ∀ e ∈ J, ∃ f : V, E f = e ∧ T i f = T₀ f := by
    refine (Filter.eventually_all_finset J).2 fun e he => ?_
    obtain ⟨f, rfl⟩ := hJ he
    exact (h f).mono fun i hi => ⟨f, rfl, hi⟩
  filter_upwards [hT, htests] with i hi htest
  let a : W := ⟨T₀, h₀⟩
  let b : W := ⟨T i, hi⟩
  let c : Module.Dual ℂ (Module.Dual ℂ W) := Module.Dual.eval ℂ W (b - a)
  have hker : Submodule.span ℂ (J : Set (Module.Dual ℂ W)) ≤ LinearMap.ker c := by
    refine Submodule.span_le.mpr fun e he => ?_
    obtain ⟨f, rfl, hf⟩ := htest e he
    change E f (b - a) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hf
  ext g
  have hzero := hker (show E g ∈ Submodule.span ℂ (J : Set (Module.Dual ℂ W)) from by
    rw [hspan]
    exact Submodule.subset_span ⟨g, rfl⟩)
  change E g (b - a) = 0 at hzero
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- Finite-dimensionality of the restriction image suffices for eventual equality
on all Fourier tests from a fixed support. -/
theorem eventually_eq_fourier_of_finiteDimensional_restriction
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
    [MeasurableSpace A] [BorelSpace A]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
    (hs : B.IsSymm) (hnd : B.Nondegenerate) (μ : AdditiveHaarMeasure A) (K : Set A)
    (J : Submodule ℂ (Distribution A))
    (hFinite : FiniteDimensional ℂ
      (J.map (restrictToLatticeTests ((isSelfDualBicharacter_pairingCharacter ψ hs hnd).annihilator K))))
    {I : Type w} (l : Filter I) (T₀ : Distribution A) (T : I → Distribution A)
    (h₀ : T₀ ∈ J) (hT : ∀ᶠ i in l, T i ∈ J)
    (h : ∀ f : SchwartzBruhat A, ∀ᶠ i in l, T i f = T₀ f) :
    ∀ᶠ i in l, ∀ f : SchwartzBruhat A, support (f : A → ℂ) ⊆ K →
      distributionFourier ψ hs hnd μ (T i) f = distributionFourier ψ hs hnd μ T₀ f := by
  let he := isSelfDualBicharacter_pairingCharacter ψ hs hnd
  let L := he.annihilator K
  let R := restrictToLatticeTests L
  let W := J.map R
  let : FiniteDimensional ℂ W := hFinite
  have hR : ∀ᶠ i in l, R (T i) = R T₀ := by
    apply eventually_eq_restriction (V := ↥(latticeInvariantTests L)) W
      (R T₀) (Submodule.mem_map_of_mem h₀) (fun i => R (T i))
    · exact hT.mono fun i hi => ⟨T i, hi, rfl⟩
    · exact fun f => h f.val
  filter_upwards [hR] with i hi f hf
  let g := pairingFourierSB ψ hs hnd μ f
  have hg : g ∈ latticeInvariantTests L := by
    intro t ht x
    change
      (∫ y, pairingCharacter ψ B (x + t) y * f y ∂μ.measure) =
        ∫ y, pairingCharacter ψ B x y * f y ∂μ.measure
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : f y = 0
    · simp [hy]
    · have hty := (he.mem_annihilator.mp ht) y (hf hy)
      rw [he.map_add_left, he.symm t y, hty, mul_one]
  exact LinearMap.congr_fun hi ⟨g, hg⟩

/-- Howe finite-dimensionality makes pointwise eventual equality of evaluations
uniform on all Fourier tests with support in a fixed compact set, for distributions
in one compact-conjugacy-supported invariant subspace. -/
def HoweLocalFourierConstancyStatement : Prop :=
  LieAlgebraHoweFinitenessStatement.{u, v} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
      (hs : B.IsSymm) (hnd : B.Nondegenerate) (μ : AdditiveHaarMeasure A)
      (ω K : Set A), IsCompact ω → IsCompact K →
      ∀ {I : Type w} (l : Filter I) (T₀ : Distribution A) (T : I → Distribution A),
        T₀ ∈ invariantSupportedIn ω → (∀ᶠ i in l, T i ∈ invariantSupportedIn ω) →
        (∀ f : SchwartzBruhat A, ∀ᶠ i in l, T i f = T₀ f) →
        ∀ᶠ i in l, ∀ f : SchwartzBruhat A, support (f : A → ℂ) ⊆ K →
          distributionFourier ψ hs hnd μ (T i) f = distributionFourier ψ hs hnd μ T₀ f

theorem howeLocalFourierConstancy : HoweLocalFourierConstancyStatement.{u, v, w} := by
  intro hHowe F _ _ _ _ _ A _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro ψ B hs hnd μ ω K hω hK I l T₀ T h₀ hT h
  let he := isSelfDualBicharacter_pairingCharacter ψ hs hnd
  exact eventually_eq_fourier_of_finiteDimensional_restriction ψ B hs hnd μ K
    (invariantSupportedIn ω) (hHowe F A ω hω _ (he.isOpen_annihilator hK))
    l T₀ T h₀ hT h

end Langlands.HarmonicAnalysis
