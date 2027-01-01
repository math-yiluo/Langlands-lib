import Langlands.Endoscopy.GeometricTransfer.ArchGeometricOrbits
import Langlands.Endoscopy.GeometricTransfer.ArchTracePartition

/-! # Stable functionals on finite unions of geometric classes -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Langlands.GroupScheme Transfer.Archimedean ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} {U : Set (rationalPoints H)}

namespace TraceClasses

/-- Combine finite presentations, allowing the empty family. -/
def iUnion {Idx : Type*} [Finite Idx] (hH : IsConnectedReductive H)
    (hθ : FiniteGeometricOuterOrder θ) {V : Idx → Set (rationalPoints H)}
    (C : ∀ i, TraceClasses θ (V i)) : TraceClasses θ (⋃ i, V i) where
  reductive := hH
  outer := hθ
  reps := ⋃ i, (C i).reps
  finite := finite_iUnion fun i => (C i).finite
  semisimple p hp := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact (C i).semisimple p hi
  mem t := by
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      obtain ⟨hs, p, hp, h⟩ := ((C i).mem t).mp hi
      exact ⟨hs, p, mem_iUnion.mpr ⟨i, hp⟩, h⟩
    · rintro ⟨hs, p, hp, h⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨i, ((C i).mem t).mpr ⟨hs, p, hi, h⟩⟩

variable (C : TraceClasses θ U)

/-- Refine a finite geometric presentation to rational conjugacy representatives
and add the unipotent parts over those representatives. -/
def orbits : OrbitRepresentatives θ U := by
  classical
  let R (p : C.reps) := geometricRepresentatives C.reductive C.outer p.val (C.semisimple _ p.prop)
  have : Finite C.reps := C.finite.to_subtype
  apply Classical.choice
  refine OrbitRepresentatives.ofSemisimple C.reductive C.outer
    (fun t ht => ((C.mem t).mp ht).1) (finite_iUnion fun p => (R p).finite) ?_ ?_
  · intro s hs
    obtain ⟨p, hp⟩ := mem_iUnion.mp hs
    have hm := (R p).inside hp
    exact (C.mem s).mpr ⟨(R p).semisimple s hm, p.val, p.prop, mem_geometricClass_iff.mp hm⟩
  · intro s hs
    obtain ⟨_, p, hp, he⟩ := (C.mem s).mp hs
    obtain ⟨r, hr, h⟩ := (R ⟨p, hp⟩).covers s (mem_geometricClass_iff.mpr he)
    exact ⟨r, mem_iUnion.mpr ⟨⟨p, hp⟩, hr⟩, h⟩

/-- A single trace fiber is itself a finite presentation. -/
def atParameter (i : C.parameters) : TraceClasses θ (C.piece i) := by
  classical
  choose p hp he using C.piece_class
  refine ⟨C.reductive, C.outer, {p i}, finite_singleton _, ?_, ?_⟩
  · rintro _ rfl
    exact C.semisimple _ (hp i)
  · intro t
    rw [he i]
    simp

end TraceClasses

variable [IsAffine H.X.left] [IsAffineHom H.X.hom] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (S : StableData E) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (k : StableConverges S W) (T : ∀ p : Regular φ, StableRepresentatives φ p)

/-- Geometric functionals on the auxiliary invariant quotient that vanish on
tests with zero stable orbital integrals. -/
def ArchIntegrals.stableAuxiliary (U : Set (rationalPoints H)) :
    Submodule ℂ (auxiliaryOver S W k U) where
  carrier := {d | ∀ f : (aux S W).tests, (∀ p, stable S W k T p f = 0) →
    d.val ((upstairs S W k).proj f) = 0}
  zero_mem' _ _ := rfl
  add_mem' {d e} hd he f hf := by
    change d.val _ + e.val _ = 0
    rw [hd f hf, he f hf, add_zero]
  smul_mem' z d hd f hf := by
    change z • d.val _ = 0
    rw [hd f hf, smul_zero]

namespace TraceClasses
variable (C : TraceClasses θ U)

theorem stable_range : LinearMap.range (forgetStable S W k T C.orbits) =
    stableAuxiliary S W k T U := by
  ext d
  change (∃ e, forgetStable S W k T C.orbits e = d) ↔ _
  constructor
  · rintro ⟨e, rfl⟩
    apply (ArchIntegrals.stableOver_iff S W k T U _).mpr
    exact ⟨e, rfl, fun y hy => forgetStable_injective S W k T C.orbits (Subtype.ext hy)⟩
  · intro hd
    obtain ⟨e, he, -⟩ := (ArchIntegrals.stableOver_iff S W k T U d).mp hd
    exact ⟨e, Subtype.ext he⟩

/-- Identify the supported continuous dual of the stable quotient with the
stable part of the finite-orbit auxiliary distributions. -/
def stableEquiv : ArchIntegrals.stableOver S W k T U ≃ₗ[ℂ] stableAuxiliary S W k T U :=
  (LinearEquiv.ofInjective (forgetStable S W k T C.orbits)
    (forgetStable_injective S W k T C.orbits)).trans
    (LinearEquiv.ofEq _ _ (C.stable_range S W k T))

@[simp] theorem stableEquiv_apply (d : ArchIntegrals.stableOver S W k T U) :
    (C.stableEquiv S W k T d).val.val = d.val.comp (stabilize S W k T) := rfl

variable [Fintype C.parameters]

theorem stableEquiv_sum (d : ∀ i, ArchIntegrals.stableOver S W k T (C.piece i)) :
    (C.stableEquiv S W k T (C.stableSum W k T d)).val =
      C.auxiliarySum W k (fun i => ((C.atParameter i).stableEquiv S W k T (d i)).val) :=
  (C.target W E).forgetStable_sum k T C.orbits (fun i => (C.atParameter i).orbits) d

end TraceClasses
end Langlands.Endoscopy.GeometricTransfer
