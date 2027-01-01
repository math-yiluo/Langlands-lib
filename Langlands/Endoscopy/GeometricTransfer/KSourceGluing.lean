import Langlands.Endoscopy.GeometricTransfer.KRegularRows
import Langlands.Endoscopy.GeometricTransfer.ArchParameter

/-! # Gluing prescribed regular values on a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 130000
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean KDiagram
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {K : MW.KSpace} (C : Data K) (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A common smooth parameter for all components, constant on regular rational orbits. -/
structure SmoothInvariant where
  value : K.points → P
  smooth : ∀ i,
    letI := (C i).affine
    letI := (C i).finiteType
    letI := (C i).norm
    letI := (C i).normedSpace
    letI := (C i).charts
    ContMDiff 𝓘(ℝ, (C i).V) 𝓘(ℝ, P) ∞ (fun x => value ⟨i, x⟩)
  constant : ∀ i (p : Regular (K.θ i)) g,
    value ⟨i, (rationalTwist (K.θ i)).conj g p.val⟩ = value ⟨i, p.val⟩

namespace SmoothInvariant
variable {C P} (τ : SmoothInvariant C P)

def index (q : Column K) : P := τ.value ⟨q.1, q.2.val⟩

private theorem component_bound (i : K.family.Index) (f : (C i).orbital.tests.Test) :
    ∃ s : Set P, IsCompact s ∧ ∀ p : Regular (K.θ i),
      (C i).orbital.tests.orbital p f ≠ 0 → τ.index ⟨i, p⟩ ∈ s := by
  let _ := (C i).affine
  let _ := (C i).affineHom
  let _ := (C i).finiteType
  let _ := (C i).norm
  let _ := (C i).normedSpace
  let _ := (C i).charts
  let _ := (C i).lie
  change (ArchTest.source 𝓘(ℝ, (C i).V) (rationalPoints _)).tests at f
  refine ⟨_, f.property.2.image (τ.smooth i).continuous, ?_⟩
  intro p hn
  by_contra hout
  apply hn
  have hz : sourceOrbital (V := (C i).V) (C i).D p f = 0 := by
    apply ArchIntegrals.orbital_zero
    intro x
    by_contra h
    exact hout ⟨_, subset_tsupport _ h, τ.constant i p x⟩
  exact (ArchIntegrals.source_apply (C i).D (C i).M (C i).V (C i).h p f).trans
    (by rw [hz, mul_zero])

/-- A compact set containing the parameters of every nonzero orbital value. -/
theorem bound (x : I C) : ∃ s : Set P, IsCompact s ∧ ∀ q : Column K,
    (invariant C).tests.eval q x ≠ 0 → τ.index q ∈ s := by
  let _ := K.family.finite
  obtain ⟨f, rfl⟩ := (invariant C).proj_surjective x
  choose s hs hv using fun i => τ.component_bound i (f i)
  exact ⟨⋃ i, s i, isCompact_iUnion hs, fun q h => mem_iUnion.mpr ⟨q.1, hv q.1 q.2 h⟩⟩

variable [FiniteDimensional ℝ P]

theorem multiply (m : P → ℂ) (hm : ContDiff ℝ ∞ m) (x : I C) :
    ∃ y : I C, ∀ q : Column K,
      (invariant C).tests.eval q y = m (τ.index q) * (invariant C).tests.eval q x := by
  have piece (i : K.family.Index) : ∃ y : (C i).orbital.Q, ∀ p : Regular (K.θ i),
      (C i).orbital.tests.eval p y = m (τ.index ⟨i, p⟩) * (C i).orbital.tests.eval p (equiv C x i) := by
    let _ := (C i).affine
    let _ := (C i).affineHom
    let _ := (C i).finiteType
    let _ := (C i).norm
    let _ := (C i).normedSpace
    let _ := (C i).charts
    let _ := (C i).lie
    exact (ArchIntegrals.invariant_parameter (C i).D (C i).M (C i).V (C i).h
      (fun t => τ.value ⟨i, t⟩) (τ.smooth i) (τ.constant i)).multiply m hm (equiv C x i)
  choose y hy using piece
  refine ⟨(equiv C).symm y, ?_⟩
  rintro ⟨i, p⟩
  rw [eval, eval, ContinuousLinearEquiv.apply_symm_apply]
  exact hy i p

private theorem bump (p : P) {U : Set P} (hu : U ∈ 𝓝 p) :
    ∃ m : P → ℂ, ContDiff ℝ ∞ m ∧ (∀ᶠ t in 𝓝 p, m t = 1) ∧ (∀ t ∉ U, m t = 0) := by
  have h : ({p} : Set P) ⊆ interior U := singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨b, hb, hb0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, P) (n := ⊤) isClosed_singleton h
  rw [nhdsSet_singleton] at hb
  refine ⟨fun t => (b t : ℂ), Complex.ofRealCLM.contDiff.comp b.contMDiff.contDiff, ?_, ?_⟩
  · exact hb.mono fun t ht => (congrArg Complex.ofReal ht).trans Complex.ofReal_one
  · exact fun t ht => (congrArg Complex.ofReal (hb0 t ht)).trans Complex.ofReal_zero

/-- Local lifts can prescribe values at an arbitrary family of regular indices.
Only the nonzero prescribed values need a compact parameter bound. -/
theorem glue {J : Type*} (q : J → Column K) (v : J → ℂ)
    (bound : ∃ s : Set P, IsCompact s ∧ ∀ i, v i ≠ 0 → τ.index (q i) ∈ s)
    (germs : ∀ p : P, ∃ U ∈ 𝓝 p, ∃ x : I C,
      ∀ i, τ.index (q i) ∈ U → (invariant C).tests.eval (q i) x = v i) :
    ∃ x : I C, ∀ i, (invariant C).tests.eval (q i) x = v i := by
  classical
  obtain ⟨s, hs, hv⟩ := bound
  choose U hu x hx using germs
  choose m hm h1 h0 using fun p => bump p (hu p)
  let V (p : P) := interior {t | m p t = 1}
  obtain ⟨F, hF⟩ := hs.elim_finite_subcover V (fun _ => isOpen_interior) (fun p _ =>
    mem_iUnion.mpr ⟨p, mem_interior_iff_mem_nhds.mpr (h1 p)⟩)
  have step (S : Finset P) : ∃ y : I C, ∀ i, (v i = 0 ∨ ∃ p ∈ S, τ.index (q i) ∈ V p) →
      (invariant C).tests.eval (q i) y = v i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun i hi => by simpa using (show v i = 0 by simpa using hi).symm⟩
    | @insert p S _ ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := τ.multiply (m p) (hm p) (x p - y)
      refine ⟨y + z, fun i hi => ?_⟩
      rw [map_add, hz, map_sub]
      by_cases hp : τ.index (q i) ∈ V p
      · have hone : m p (τ.index (q i)) = 1 :=
          interior_subset (s := {t | m p t = 1}) hp
        have hmem : τ.index (q i) ∈ U p := by
          by_contra h
          exact one_ne_zero (hone.symm.trans (h0 p _ h))
        rw [hone, one_mul, hx p i hmem, add_sub_cancel]
      · have old : (invariant C).tests.eval (q i) y = v i := by
          apply hy i
          rcases hi with h | ⟨r, hr, h⟩
          · exact Or.inl h
          · rcases Finset.mem_insert.mp hr with rfl | hr
            · exact (hp h).elim
            · exact Or.inr ⟨r, hr, h⟩
        rw [old]
        by_cases hu' : τ.index (q i) ∈ U p
        · rw [hx p i hu', sub_self, mul_zero, add_zero]
        · rw [h0 p _ hu', zero_mul, add_zero]
  obtain ⟨y, hy⟩ := step F
  refine ⟨y, fun i => hy i (or_iff_not_imp_left.mpr fun hi => ?_)⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hF (hv i hi))
  obtain ⟨h, ht⟩ := mem_iUnion.mp hp
  exact ⟨p, h, ht⟩

end SmoothInvariant
end Langlands.Endoscopy.GeometricTransfer.KOrbital
