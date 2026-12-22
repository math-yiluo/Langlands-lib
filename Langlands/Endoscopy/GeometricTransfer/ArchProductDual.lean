import Langlands.Endoscopy.GeometricTransfer.ArchProduct
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Continuous geometric duals on finitely many components -/

noncomputable section
open Set
open scoped Classical
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Family
open SimultaneousTransfer

universe u v w t
variable {ι : Type} (A : ι → ArchOrbital.{u,v,w}) (m : HaarFrame.{u})

/-- Extension by zero from a component on the orbital quotient. -/
def inject (i : ι) : (A i).Q →L[ℂ] (family A m).Q :=
  (equiv A m).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun i => (A i).Q) i)

theorem inject_proj (i : ι) (f : (A i).tests.Test) :
    inject A m i ((A i).proj f) = (family A m).proj
      (Pi.single (M := fun i => (A i).tests.Test) i f) := by
  apply (equiv A m).injective
  change equiv A m ((equiv A m).symm (Pi.single (M := fun i => (A i).Q) i ((A i).proj f))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext j
  rw [equiv_proj]
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

/-- Restrict a continuous functional to the component quotients. -/
def restrict : ((family A m).Q →L[ℂ] ℂ) →ₗ[ℂ] (∀ i, (A i).Q →L[ℂ] ℂ) where
  toFun δ i := δ.comp (inject A m i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sum_restrict [Fintype ι] (δ : (family A m).Q →L[ℂ] ℂ) (x : (family A m).Q) :
    ∑ i, restrict A m δ i (equiv A m x i) = δ x := by
  have h := ContinuousLinearMap.sum_comp_single ℂ (fun i => (A i).Q)
    (δ.comp (equiv A m).symm.toContinuousLinearMap) (equiv A m x)
  exact h.trans (congrArg δ ((equiv A m).symm_apply_apply x))

variable [Finite ι]

/-- The continuous dual of the finite family, in component coordinates. -/
def dual : ((family A m).Q →L[ℂ] ℂ) ≃ₗ[ℂ] (∀ i, (A i).Q →L[ℂ] ℂ) := by
  letI := Fintype.ofFinite ι
  refine LinearEquiv.ofBijective (restrict A m) ⟨?_, ?_⟩
  · intro δ ε h
    apply ContinuousLinearMap.ext
    intro x
    rw [← sum_restrict A m δ x, ← sum_restrict A m ε x, h]
  · intro d
    let e := (equiv A m).toContinuousLinearMap
    refine ⟨∑ i, (d i).comp ((ContinuousLinearMap.proj i).comp e), ?_⟩
    funext i
    apply ContinuousLinearMap.ext
    intro x
    change (∑ j, (d j).comp ((ContinuousLinearMap.proj j).comp e)) (inject A m i x) = d i x
    rw [sum_apply, Finset.sum_eq_single i]
    · simp [e, inject]
    · intro j _ hji
      simp [e, inject, Pi.single_eq_of_ne hji]
    · simp

/-- Restriction and recombination preserve exactly the support condition. -/
theorem supported_iff (S : Set (Σ i, (A i).X)) (δ : (family A m).Q →L[ℂ] ℂ) :
    δ ∈ (family A m).supported S ↔ ∀ i, dual A m δ i ∈ (A i).supported
      (Sigma.mk (β := fun i => (A i).X) i ⁻¹' S) := by
  constructor
  · intro hδ i f hf
    change δ (inject A m i ((A i).proj f)) = 0
    rw [inject_proj]
    apply hδ
    refine (away A m _ _).mpr ?_
    intro j
    by_cases h : j = i
    · subst j
      simpa using hf
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · intro h f hf
    let := Fintype.ofFinite ι
    rw [← sum_restrict A m δ]
    exact Finset.sum_eq_zero fun i _ => h i (f i) ((away A m S f).mp hf i)

variable {O : ι → Type t} (orb : ∀ i, O i → Set (A i).X)

/-- Component orbits tagged by the component of their representatives. -/
def orbits (p : Σ i, O i) : Set (Σ i, (A i).X) :=
  Sigma.mk (β := fun i => (A i).X) p.1 '' orb p.1 p.2

theorem geometric_iff (δ : (family A m).Q →L[ℂ] ℂ) :
    δ ∈ (family A m).geometric (orbits A orb) ↔
      ∀ i, dual A m δ i ∈ (A i).geometric (orb i) := by
  constructor
  · rintro ⟨s, hs, hδ⟩ i
    have hinj : Function.Injective (Sigma.mk (β := O) i) := by
      intro x y h
      cases h
      rfl
    refine ⟨Sigma.mk (β := O) i ⁻¹' s, hs.preimage hinj.injOn,
      (A i).supported_mono ?_ ((supported_iff A m _ _).mp hδ i)⟩
    intro x hx
    obtain ⟨⟨j, o⟩, ho, y, hy, he⟩ := Set.mem_iUnion₂.mp hx
    change (Sigma.mk (β := fun i => (A i).X) j y) = ⟨i, x⟩ at he
    cases he
    exact Set.mem_iUnion₂.mpr ⟨o, ho, hy⟩
  · intro h
    choose s hs hδ using h
    refine ⟨⋃ i, Sigma.mk (β := O) i '' s i,
      Set.finite_iUnion fun i => (hs i).image _, (supported_iff A m _ _).mpr ?_⟩
    intro i
    apply (A i).supported_mono _ (hδ i)
    intro x hx
    obtain ⟨o, ho, hy⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨⟨i, o⟩, Set.mem_iUnion.mpr ⟨i, o, ho, rfl⟩, x, hy, rfl⟩

theorem geomAt_iff (S : Set (Σ i, (A i).X)) (δ : (family A m).Q →L[ℂ] ℂ) :
    δ ∈ (family A m).geomAt (orbits A orb) S ↔
      ∀ i, dual A m δ i ∈ (A i).geomAt (orb i)
        (Sigma.mk (β := fun i => (A i).X) i ⁻¹' S) := by
  simp only [geomAt, Submodule.mem_inf, geometric_iff, supported_iff, forall_and]

end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Family
