import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetDatum
import Langlands.Automorphic.OperatorCompactCompatibility
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Averaging over the compact archimedean Levi

Point evaluations on finite-dimensional function spaces, continuous coordinates of compact
orbits of realized automorphic forms, and right invariance of the Haar probability measure of
`K_(M,∞)`. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u

open scoped Classical

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open MeasureTheory NumberField

section Evaluations

variable {M X : Type*} [AddCommGroup M] [Module ℂ M]

/-- A linear functional on a finite-dimensional subspace `V` is a finite linear combination of
the point evaluations `v ↦ E v x`, if the linear map `E` to functions is injective on `V`. -/
theorem exists_dual_eq_sum_eval (V : Submodule ℂ M) [FiniteDimensional ℂ V]
    (E : M →ₗ[ℂ] (X → ℂ)) (hE : ∀ v ∈ V, E v = 0 → v = 0) (L : Module.Dual ℂ V) :
    ∃ (s : Finset X) (γ : X → ℂ), ∀ v : V, L v = ∑ x ∈ s, γ x * E v.val x := by
  let D : Submodule ℂ (Module.Dual ℂ V) :=
    Submodule.span ℂ (Set.range fun x : X => (LinearMap.proj x).comp (E.comp V.subtype))
  have : FiniteDimensional ℂ (Module.Dual ℂ V) := Subspace.instModuleDualFiniteDimensional
  have : FiniteDimensional ℂ D := FiniteDimensional.finiteDimensional_submodule D
  have hco : D.dualCoannihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_dualCoannihilator] at hv
    have h0 : E v.val = 0 := by
      funext x
      exact hv _ (Submodule.subset_span ⟨x, rfl⟩)
    exact Subtype.ext (hE v.val v.property h0)
  have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := D)
  rw [hco, Submodule.dualAnnihilator_bot] at h
  have hL : L ∈ D := h ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hL
  refine ⟨c.support, fun x => c x, fun v => ?_⟩
  rw [← hc, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rfl

/-- Coordinates in a basis of a finite-dimensional subspace, along a family of vectors whose
point evaluations depend continuously on a parameter, depend continuously on the parameter. -/
theorem continuous_basis_repr {G : Type*} [TopologicalSpace G] (V : Submodule ℂ M)
    [FiniteDimensional ℂ V] (E : M →ₗ[ℂ] (X → ℂ)) (hE : ∀ v ∈ V, E v = 0 → v = 0)
    {ι : Type*} (b : Module.Basis ι ℂ V) (v : G → V)
    (hv : ∀ x, Continuous fun g => E (v g).val x) (i : ι) :
    Continuous fun g => b.repr (v g) i := by
  obtain ⟨s, γ, hγ⟩ := exists_dual_eq_sum_eval V E hE (b.coord i)
  have h : (fun g => b.repr (v g) i) = fun g => ∑ x ∈ s, γ x * E (v g).val x := by
    funext g
    exact hγ (v g)
  rw [h]
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (hv x)

end Evaluations

section Orbit

open Automorphic

variable {F : Type u} [Field F] [NumberField F] {n : ℕ}

private local instance (m : ℕ) : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

/-- The functions on `GL_n(𝔸)` of the vectors of a realization. -/
def evalMap (S : OperatorRealization F n) : S.Space →ₗ[ℂ] (AdelicGL F n → ℂ) where
  toFun x := ContinuousRationalFunctions.evaluate F n (S.toContinuous x)
  map_add' x y := by
    funext g
    rw [map_add]
    rfl
  map_smul' c x := by
    funext g
    rw [map_smul]
    rfl

theorem evalMap_apply (S : OperatorRealization F n) (x : S.Space) (g : AdelicGL F n) :
    evalMap S x g = ContinuousRationalFunctions.evaluate F n (S.toContinuous x) g := rfl

theorem evalMap_injective (S : OperatorRealization F n) : Function.Injective (evalMap S) := by
  intro x y h
  apply S.toContinuous_injective
  apply ContinuousRationalFunctions.toContinuousMap_injective
  ext g
  exact congrFun h g

/-- The compact orbit of a realized vector is a finite combination of fixed vectors of its orbit
span with continuous coefficients. -/
theorem exists_compact_expansion (S : OperatorRealization F n) (x : S.Space) :
    ∃ (m : ℕ) (u : Fin m → S.Space) (α : Fin m → standardInfiniteCompact F n → ℂ),
      (∀ i, Continuous (α i)) ∧
      (∀ i, u i ∈ FiniteVectors.orbitSpan S.compactRepresentation x) ∧
      ∀ k, S.compactRepresentation k x = ∑ i, α i k • u i := by
  let V := FiniteVectors.orbitSpan S.compactRepresentation x
  haveI : FiniteDimensional ℂ V := S.compactRepresentation_isFiniteVector x
  let b := Module.finBasis ℂ V
  let v : standardInfiniteCompact F n → V := fun k =>
    ⟨S.compactRepresentation k x, FiniteVectors.action_mem_orbitSpan _ k x⟩
  refine ⟨Module.finrank ℂ V, fun i => (b i).val, fun i k => b.repr (v k) i, ?_,
    fun i => (b i).property, ?_⟩
  · intro i
    refine continuous_basis_repr V (evalMap S)
      (fun w _ hw => evalMap_injective S (hw.trans (map_zero _).symm)) b v ?_ i
    intro g
    change Continuous fun k : standardInfiniteCompact F n =>
      ContinuousRationalFunctions.evaluate F n (S.toContinuous x) (g * AdelicGL.ofInfinite F n k.val)
    exact (ContinuousRationalFunctions.continuous_evaluate F n _).comp
      (continuous_const.mul ((AdelicGL.ofInfinite F n).continuous.comp continuous_subtype_val))
  · intro k
    have h := congrArg Subtype.val (b.sum_repr (v k))
    rw [Submodule.coe_sum] at h
    simpa only [Submodule.coe_smul] using h.symm

end Orbit

section Haar

variable (F : Type u) [Field F] [NumberField F] (r t : ℕ)

omit [NumberField F] in
theorem compactLeviHaar_univ :
    (letI : MeasurableSpace (compactLevi F r t) := borel _
    compactLeviHaar F r t Set.univ) = 1 := by
  letI : MeasurableSpace (compactLevi F r t) := borel _
  haveI : BorelSpace (compactLevi F r t) := ⟨rfl⟩
  have h := Measure.haarMeasure_self (G := compactLevi F r t) (K₀ := ⊤)
  rw [TopologicalSpace.PositiveCompacts.coe_top] at h
  exact h

omit [NumberField F] in
/-- Right invariance of the Haar probability measure of the compact group `K_(M,∞)`. -/
theorem integral_compactLeviHaar_mul_right (f : compactLevi F r t → ℂ) (g : compactLevi F r t) :
    (letI : MeasurableSpace (compactLevi F r t) := borel _
    ∫ κ, f (κ * g) ∂compactLeviHaar F r t) =
      (letI : MeasurableSpace (compactLevi F r t) := borel _
      ∫ κ, f κ ∂compactLeviHaar F r t) := by
  letI : MeasurableSpace (compactLevi F r t) := borel _
  haveI : BorelSpace (compactLevi F r t) := ⟨rfl⟩
  let μ := compactLeviHaar F r t
  haveI : IsProbabilityMeasure μ := ⟨compactLeviHaar_univ F r t⟩
  haveI : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  haveI : IsProbabilityMeasure (Measure.map (· * g) μ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).mpr inferInstance
  haveI : T2Space (compactLevi F r t) := inferInstance
  haveI : R1Space (compactLevi F r t) := T2Space.r1Space
  haveI : CompactSpace (compactLevi F r t) := compactSpace_compactLevi F r t
  haveI : WeaklyLocallyCompactSpace (compactLevi F r t) :=
    instWeaklyLocallyCompactSpaceOfCompactSpace
  haveI : LocallyCompactSpace (compactLevi F r t) :=
    WeaklyLocallyCompactSpace.locallyCompactSpace
  have hmap : Measure.map (· * g) μ = μ :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hp : MeasurePreserving (MeasurableEquiv.mulRight g) μ μ :=
    ⟨(MeasurableEquiv.mulRight g).measurable, hmap⟩
  exact hp.integral_comp' f

end Haar

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
