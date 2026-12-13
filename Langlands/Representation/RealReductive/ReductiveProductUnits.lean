import Langlands.Representation.RealReductive.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Shimura

variable {A C G : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  [Ring C] [Algebra ℝ C] [FiniteDimensional ℝ C]
  [TopologicalSpace C] [IsModuleTopology ℝ C] [IsTopologicalRing C]
  (d : AlgebraInvolution ℝ C) (hd : d.IsPositive)

/-- The factorwise adjoint on the product algebra. -/
def productDagger : AlgebraInvolution ℝ (A × C) where
  linear := R.dagger.linear.prodMap d.linear
  map_one := Prod.ext R.dagger.map_one d.map_one
  map_mul _ _ := Prod.ext (R.dagger.map_mul _ _) (d.map_mul _ _)
  involutive _ := Prod.ext (R.dagger.involutive _) (d.involutive _)

omit [TopologicalSpace C] [IsModuleTopology ℝ C] [IsTopologicalRing C] in
include hd in
private theorem productDagger_positive : (R.productDagger d).IsPositive := by
  rintro ⟨a, c⟩ h
  change 0 < LinearMap.trace ℝ (A × C) ((LinearMap.mulLeft ℝ (R.dagger a * a)).prodMap
    (LinearMap.mulLeft ℝ (d c * c)))
  rw [LinearMap.trace_prodMap']
  by_cases ha : a = 0
  · subst a
    have hc : c ≠ 0 := fun hc => h (Prod.ext rfl hc)
    simpa using hd c hc
  by_cases hc : c = 0
  · subst c
    simpa using R.dagger_isPositive a ha
  exact add_pos (R.dagger_isPositive a ha) (hd c hc)

omit [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
  [FiniteDimensional ℝ C] [TopologicalSpace C] [IsModuleTopology ℝ C] [IsTopologicalRing C] in
private theorem polynomial_comp_fst {p : A → ℝ} (hp : p ∈ polynomialFunctions A) :
    (fun x : A × C => p x.1) ∈ polynomialFunctions (A × C) := by
  induction hp using Algebra.adjoin_induction with
  | mem l hl =>
    obtain ⟨l, rfl⟩ := hl
    exact dual_mem_polynomialFunctions (l.comp (LinearMap.fst ℝ A C))
  | algebraMap c => exact const_mem_polynomialFunctions c
  | add _ _ _ _ hp hq => exact Subalgebra.add_mem _ hp hq
  | mul _ _ _ _ hp hq => exact Subalgebra.mul_mem _ hp hq

/-- Adjoining the full unit group of a finite dimensional algebra with positive
involution as a direct factor in the realization. -/
def productUnits (hd : d.IsPositive) : RealReductiveGroup (A × C) (G × Cˣ) where
  dagger := R.productDagger d
  dagger_isPositive := R.productDagger_positive d hd
  toUnits := MulEquiv.prodUnits.symm.toMonoidHom.comp (R.toUnits.prodMap (MonoidHom.id Cˣ))
  isEmbedding := Homeomorph.prodUnits.symm.isEmbedding.comp
    (R.isEmbedding.prodMap (Topology.IsEmbedding.id (X := Cˣ)))
  equations := (fun p (x : A × C) => p x.1) '' R.equations
  equations_le := by
    rintro _ ⟨p, hp, rfl⟩
    exact polynomial_comp_fst (R.equations_le hp)
  hull := R.hull.comap (Units.map (MonoidHom.fst A C))
  mem_hull u := by
    rw [Subgroup.mem_comap, R.mem_hull]
    constructor
    · rintro h _ ⟨p, hp, rfl⟩
      exact h p hp
    · exact fun h p hp => h _ ⟨p, hp, rfl⟩
  dagger_mem_hull u hu := R.dagger_mem_hull (Units.map (MonoidHom.fst A C) u) hu
  range_le := by
    rintro _ ⟨g, rfl⟩
    exact R.toUnits_mem_hull g.1
  isOpen_range := by
    let H := R.hull.comap (Units.map (MonoidHom.fst A C))
    let F : H → R.hull := fun u => ⟨(MulEquiv.prodUnits u.val).1, u.property⟩
    have hc : Continuous F :=
      (Homeomorph.prodUnits.continuous.comp continuous_subtype_val).fst.subtype_mk _
    convert R.isOpen_range.preimage hc using 1
    ext u
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g.1, congrArg (fun x : (A × C)ˣ => (MulEquiv.prodUnits x).1) hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨(g, (MulEquiv.prodUnits u.val).2), Units.ext (Prod.ext (congrArg Units.val hg) rfl)⟩
  dagger_mem_range g := by
    obtain ⟨g', hg'⟩ := R.dagger_mem_range g.1
    exact ⟨(g', d.units g.2), Units.ext (Prod.ext (congrArg Units.val hg') rfl)⟩

end Langlands.RealReductive.RealReductiveGroup
