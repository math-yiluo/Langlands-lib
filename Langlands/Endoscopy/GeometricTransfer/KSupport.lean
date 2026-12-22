import Langlands.Endoscopy.GeometricTransfer.KOrbital
import Langlands.Endoscopy.GeometricTransfer.ArchSupport
import Langlands.Endoscopy.GeometricTransfer.ArchProductDual

/-! # Geometric distributions over semisimple sets in real K-spaces -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}

namespace Component
variable (c : Component α)

/-- Rational orbits in the component. -/
def orbit (x : rationalPoints G) : Set c.orbital.X :=
  {y | (rationalTwist α).IsConjugate ⊤ x y}

/-- The single component part of the prescribed geometric space. -/
def geomOver (S : Set (rationalPoints G)) : Submodule ℂ (c.orbital.Q →L[ℂ] ℂ) := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  letI := c.lie
  exact ArchIntegrals.sourceOver c.D c.M c.V c.h S

@[simp] theorem over_empty : c.geomOver ∅ = ⊥ := by
  change c.orbital.geomAt c.orbit (overSemisimple α ∅) = ⊥
  have he : (overSemisimple α ∅ : Set c.orbital.X) = ∅ := overSemisimple_empty α
  rw [he]
  exact eq_bot_iff.mpr (inf_le_right.trans c.orbital.supported_empty.le)

end Component

variable {K : MW.KSpace} (C : Data K)

/-- The component intersection, allowing the empty set. -/
def part (O : Set K.points) (i : K.family.Index) : Set (K.family.component i).points :=
  {x | ⟨i, x⟩ ∈ O}

/-- The semisimple members of the stable class through `s`. -/
def stableClass (K : MW.KSpace) (s : K.points) : Set K.points :=
  {t | K.Semisimple t ∧ K.Conjugate s t}

/-- Points with semisimple part in the specified set of the disjoint union. -/
def locus (O : Set K.points) : Set K.points :=
  {x | x.2 ∈ overSemisimple (K.θ x.1) (part O x.1)}

/-- Global geometric distributions on the K-space. -/
def geometric : Submodule ℂ (I C →L[ℂ] ℂ) :=
  (invariant C).geometric (Family.orbits (fun i => (C i).orbital) (fun i => (C i).orbit))

/-- The geometric subspace with prescribed semisimple support. -/
def geomOver (O : Set K.points) : Submodule ℂ (I C →L[ℂ] ℂ) :=
  geometric C ⊓ (invariant C).supported (locus O)

/-- The space for the stable semisimple class of `s`. -/
abbrev atClass (s : K.points) := geomOver C (stableClass K s)

/-- The inclusion of a component quotient into the full K-space quotient. -/
def inject (i : K.family.Index) : (C i).orbital.Q →L[ℂ] I C :=
  Family.inject (fun i => (C i).orbital) measureFrame i

/-- Coordinate description of the full continuous dual. -/
def dual : (I C →L[ℂ] ℂ) ≃ₗ[ℂ] (∀ i, (C i).orbital.Q →L[ℂ] ℂ) := by
  letI := K.family.finite
  exact Family.dual (fun i => (C i).orbital) measureFrame

theorem dual_apply (d : I C →L[ℂ] ℂ) (i : K.family.Index) :
    dual C d i = d.comp (inject C i) := rfl

theorem mem_geometric (d : I C →L[ℂ] ℂ) : d ∈ geometric C ↔
    ∀ i, dual C d i ∈ (C i).orbital.geometric (C i).orbit := by
  let _ := K.family.finite
  exact Family.geometric_iff (fun i => (C i).orbital) measureFrame (fun i => (C i).orbit) d

variable (O : Set K.points)

theorem mem_over (d : I C →L[ℂ] ℂ) : d ∈ geomOver C O ↔
    ∀ i, dual C d i ∈ (C i).geomOver (part O i) := by
  let _ := K.family.finite
  exact Family.geomAt_iff (fun i => (C i).orbital) measureFrame (fun i => (C i).orbit) (locus O) d

/-- The continuous distribution space is the direct sum over the finite component set. -/
def split : geomOver C O ≃ₗ[ℂ] (∀ i, (C i).geomOver (part O i)) where
  toFun d i := ⟨dual C d.val i, (mem_over C O _).mp d.property i⟩
  invFun e := ⟨(dual C).symm (fun i => (e i).val), (mem_over C O _).mpr (by
    rw [LinearEquiv.apply_symm_apply]
    exact fun i => (e i).property)⟩
  left_inv d := Subtype.ext ((dual C).symm_apply_apply d.val)
  right_inv e := by
    funext i
    apply Subtype.ext
    exact congrFun ((dual C).apply_symm_apply (fun i => (e i).val)) i
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem split_apply (d : geomOver C O) (i : K.family.Index) :
    (split C O d i).val = d.val.comp (inject C i) := rfl

theorem sum_split [Fintype K.family.Index] (d : geomOver C O) (f : I C) :
    ∑ i, (split C O d i).val (equiv C f i) = d.val f :=
  Family.sum_restrict (fun i => (C i).orbital) measureFrame d.val f

theorem split_zero_of_empty (i : K.family.Index) (hi : part O i = ∅) (d : geomOver C O) :
    split C O d i = 0 := by
  apply Subtype.ext
  have hm := (split C O d i).property
  exact (show (split C O d i).val ∈ (⊥ : Submodule ℂ ((C i).orbital.Q →L[ℂ] ℂ)) from
    (show (C i).geomOver (part O i) = ⊥ by rw [hi, Component.over_empty]) ▸ hm)

@[simp] theorem over_empty : geomOver C ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  intro d hd
  change d = 0
  apply (dual C).injective
  funext i
  exact congrArg Subtype.val (split_zero_of_empty C ∅ i rfl ⟨d, hd⟩)

end Langlands.Endoscopy.GeometricTransfer.KOrbital
