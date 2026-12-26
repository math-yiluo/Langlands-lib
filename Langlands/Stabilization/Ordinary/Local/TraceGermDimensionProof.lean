import Langlands.Stabilization.Ordinary.Local.TraceGermDimension
import Langlands.Stabilization.Ordinary.Local.FiniteOrbitImageProof
import Langlands.Stabilization.Ordinary.Local.TraceFiberRestrictionProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # From full trace fibers to the dimension of orbital germs -/

open TopologicalSpace AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology
open Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

private theorem sum_range_bound {I : Type} [Fintype I] [DecidableEq I] {M : I → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    {V : Type u} [AddCommGroup V] [Module ℂ V] (T : (∀ i, M i) →ₗ[ℂ] V)
    (hs : Function.Surjective T) (n : I → ℕ)
    (h : ∀ i, let q := T.comp (LinearMap.single ℂ M i)
              FiniteDimensional ℂ (LinearMap.range q) ∧ Module.finrank ℂ (LinearMap.range q) ≤ n i) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ ∑ i, n i := by
  let q := fun i => T.comp (LinearMap.single ℂ M i)
  let L := fun i => LinearMap.range (q i)
  let : ∀ i, FiniteDimensional ℂ (L i) := fun i => (h i).1
  let p : (∀ i, L i) →ₗ[ℂ] V := {
    toFun := fun x => ∑ i, (x i).val
    map_add' := fun x y => by simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply,
      Finset.smul_sum] }
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨f, rfl⟩ := hs a
    refine ⟨fun i => ⟨q i (f i), f i, rfl⟩, ?_⟩
    change ∑ i, T (Pi.single i (f i)) = T f
    rw [← map_sum, Finset.univ_sum_single]
  refine ⟨FiniteDimensional.of_surjective p hp, (LinearMap.finrank_le_finrank_of_surjective hp).trans ?_⟩
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_le_sum fun i _ => (h i).2

private theorem local_component_topology (K : Type) [Field K] [CharZero K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] (C : Component K) :
    IsTopologicalGroup C.points ∧ T2Space C.points ∧ LocallyCompactSpace C.points ∧
      TotallyDisconnectedSpace C.points ∧ SigmaCompactSpace C.points := by
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := C.reductive.smooth
  have hl : LocallyCompactSpace C.points := rationalPoint_locallyCompactSpace K C.G
  have hd : TotallyDisconnectedSpace C.points :=
    rationalPoint_totallyDisconnectedSpace_of_localField K C.G.X
  have : SecondCountableTopology C.points := rationalPoint_secondCountableTopology K C.G
  exact ⟨C.isTopologicalGroup_points, C.t2Space_points, hl, hd, inferInstance⟩

section Component

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
  {H : LocalTestData (Sum.inr v : Place F)} [DecidableEq H.I]
  {V : Type u} [AddCommGroup V] [Module ℂ V]

private theorem component_bound (X : ∀ i, Set (H.C i).points)
    (T : H.Test →ₗ[ℂ] V)
    (hT : ∀ (f b : H.Test) (y : ∀ i, (H.C i).points),
      (∀ j, ∀ a ∈ X j, (b j).val a = (f j).val ((y j)⁻¹ * a * y j)) → T b = T f)
    (i : H.I) (hZ : IsSigmaCompact (Set.range (H.embed i))) (hX : IsClosed (X i))
    (hz : ∀ z, ∀ a ∈ X i, H.embed i z * a ∈ X i)
    (hy : ∀ y, ∀ a ∈ X i, y⁻¹ * a * y ∈ X i)
    (R : Finset (H.C i).points) (hr : ∀ a ∈ X i, ∃ r ∈ R, a ∈ orbitPatchSet (H := H) i ⊤ r) :
    let q := T.comp (LinearMap.single ℂ (fun j => ↥(H.componentTests j)) i)
    FiniteDimensional ℂ (LinearMap.range q) ∧ Module.finrank ℂ (LinearMap.range q) ≤ R.card := by
  let : ValuativeRel (AtPlace F (Sum.inr v)) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (AtPlace F (Sum.inr v)) := (CompletionPadic.topologicalData v).localField
  obtain ⟨hg, ht, hl, hd, hs⟩ := local_component_topology _ (H.C i)
  intro q
  apply finiteOrbitImage F v H i hZ R (X i) hX hz hy hr V q
  · intro y f
    apply hT _ _ (Pi.mulSingle i y)
    intro j a _
    by_cases h : j = i
    · subst j
      simp only [LinearMap.single_apply, Pi.single_eq_same, Pi.mulSingle_eq_same]
      rfl
    · simp only [LinearMap.single_apply, Pi.single_eq_of_ne h]
      rfl
  · intro f hf
    rw [← map_zero T]
    apply hT _ _ 1
    intro j a ha
    by_cases h : j = i
    · subst j
      simp only [LinearMap.single_apply, Pi.single_eq_same]
      exact hf a ha
    · simp only [LinearMap.single_apply, Pi.single_eq_of_ne h]
      rfl

end Component

/-- Bound the genuine local germ quotient using full fibers on all components. -/
theorem traceGermDimension : TraceGermDimensionStatement.{s} := by
  classical
  intro F _ _ v H m hc hZ J n ρ hz π p C hC R hr A Q
  let : Fintype H.I := @Fintype.ofFinite _ H.finite
  have : T2Space (AtPlace F (Sum.inr v)) := inferInstanceAs (T2Space (FiniteCompletion F v))
  obtain ⟨hs, _, hT⟩ := traceFiberRestriction F v H m hc J n ρ hz C hC
  let T : H.Test →ₗ[ℂ] Q := orbitalTestGerm m hc p C
  apply sum_range_bound T hs (fun i => (R i).card)
  intro i
  have hp := orbitalTraceParameter _ (H.C i) J (n i) (ρ i)
  apply component_bound (H := H) (fun j => π j ⁻¹' C) T hT i (hZ i)
    (hC.isClosed.preimage hp.1) _ _ (R i) (hr i)
  · intro z a ha
    change π i (H.embed i z * a) ∈ C
    rwa [show π i (H.embed i z * a) = π i a from hp.2.2.2.2 _ (hz i z) a]
  · intro y a ha
    change π i (y⁻¹ * a * y) ∈ C
    rwa [show π i (y⁻¹ * a * y) = π i a from hp.2.2.2.1 a y]

end Langlands.Stabilization.Ordinary.Local
