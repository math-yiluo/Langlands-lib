import Langlands.Stabilization.Elliptic.KerOneFiniteLevel
import Langlands.Stabilization.Descent.CentreLocalization

/-! # The obstruction to lifting the central cocycle of a descended parameter -/

noncomputable section

open CategoryTheory Langlands.Galois Langlands.GaloisCohomology Langlands.ProfiniteCohomology
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F] [NumberField F]

variable (A : Rep.{0} ℤ Gal(AlgebraicClosure F/F)) [IsSmoothRep A]

/-- The ordinary coboundary, with sign `σ b - b`. Translating the parameter
by `b` therefore subtracts this cocycle from `s σ(s)⁻¹` in additive notation. -/
def boundary : A →+ cocycles A 1 where
  toFun b := toCocycle A (fun g => A.ρ g b - b)
    ((isLocallyConstant_apply A b).comp (fun x => x - b)) (by
      intro g h
      rw [map_mul, Module.End.mul_apply, map_sub]
      abel)
  map_zero' := by
    apply Elliptic.KerOneFiniteLevel.cocycles_ext
    intro g
    rw [val_toCocycle, val_zero, map_zero, sub_zero]
  map_add' := by
    intro b c
    apply Elliptic.KerOneFiniteLevel.cocycles_ext
    intro g
    rw [val_add, val_toCocycle, val_toCocycle, val_toCocycle, map_add]
    abel

omit [NumberField F] in
@[simp] theorem val_boundary (b : A) (g : Gal(AlgebraicClosure F/F)) :
    val A (boundary A b) g = A.ρ g b - b := by
  simp [boundary]

omit [NumberField F] in
theorem class_zero (a : cocycles A 1) :
    cohomologyπ A 1 a = 0 ↔ ∃ b, boundary A b = a := by
  rw [cohomologyπ_one_eq_zero_iff]
  refine exists_congr fun b => ⟨fun h => Elliptic.KerOneFiniteLevel.cocycles_ext A fun g => ?_, ?_⟩
  · exact (val_boundary A b g).trans (h g).symm
  · rintro rfl g
    exact val_boundary A b g

/-- Continuous cocycles whose classes are trivial at all places. -/
def localKernel : AddSubgroup (cocycles A 1) :=
  (absoluteSha (PlaceEmbeddings.standard F) A 1).comap (cohomologyπ A 1).hom.toAddMonoidHom

theorem boundary_mem (b : A) : boundary A b ∈ localKernel A := by
  change cohomologyπ A 1 (boundary A b) ∈ absoluteSha (PlaceEmbeddings.standard F) A 1
  rw [(class_zero A _).mpr ⟨b, rfl⟩]
  exact AddSubgroup.zero_mem _

variable {A} {B : Rep.{0} ℤ Gal(AlgebraicClosure F/F)} [IsSmoothRep B] (f : A ⟶ B)

/-- The map on cocycles given by the comparison of the two centres. -/
def push : cocycles A 1 →+ cocycles B 1 :=
  (HomologicalComplex.cyclesMap (coeffCochainsMap f) 1).hom.toAddMonoidHom

omit [NumberField F] in
theorem val_push (z : cocycles A 1) (g : Gal(AlgebraicClosure F/F)) :
    val B (push f z) g = f.hom (val A z g) :=
  congrFun (cochainOf_cocycleι_cyclesMap f z) (fun _ => g)

omit [NumberField F] in
theorem push_boundary (b : A) : push f (boundary A b) = boundary B (f.hom b) := by
  apply Elliptic.KerOneFiniteLevel.cocycles_ext
  intro g
  rw [val_push, val_boundary, val_boundary, map_sub, Rep.hom_comm_apply]

/-- Cocycles of the larger centre induced by locally trivial cocycles
in the smaller centre, with equality of representatives. -/
def induced : AddSubgroup (cocycles B 1) := (localKernel A).map (push f)

/-- Representatives of the allowed translations of an endoscopic parameter. -/
def translations : AddSubgroup B := (induced f).comap (boundary B)

/-- The image of the ambient dual centre in the descendant centre. -/
def ambient : AddSubgroup B := f.hom.toAddMonoidHom.range

theorem ambient_le : ambient f ≤ translations f := by
  rintro _ ⟨b, rfl⟩
  exact ⟨_, boundary_mem A b, push_boundary f b⟩

abbrev quotient := QuotientAddGroup.mk' (ambient f)

/-- The subgroup of the quotient used for twisting in Proposition 3.1. -/
def twists : AddSubgroup (B ⧸ ambient f) := (translations f).map (quotient f)

/-- Lifts of the specified cocycle by changing the representative of the
parameter by a point of the descendant centre, modulo the ambient centre. -/
def lifts (a : cocycles B 1) : Set (B ⧸ ambient f) :=
  quotient f '' {b | a - boundary B b ∈ induced f}

theorem mem_twists (b : B) : quotient f b ∈ twists f ↔ boundary B b ∈ induced f := by
  constructor
  · rintro ⟨c, hc, he⟩
    have h : b - c ∈ ambient f := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
    exact (sub_add_cancel b c) ▸ (translations f).add_mem (ambient_le f h) hc
  · exact fun h => ⟨b, h, rfl⟩

theorem mem_lifts (a : cocycles B 1) (b : B) :
    quotient f b ∈ lifts f a ↔ a - boundary B b ∈ induced f := by
  constructor
  · rintro ⟨c, hc, he⟩
    have h : c - b ∈ ambient f := QuotientAddGroup.eq_iff_sub_mem.mp he
    have hm : boundary B (c - b) ∈ induced f := ambient_le f h
    rw [map_sub] at hm
    exact sub_add_sub_cancel a _ _ ▸ (induced f).add_mem hc hm
  · exact fun h => ⟨b, h, rfl⟩

/-- Every twist is Galois fixed modulo the ambient centre. The stronger
condition on its connecting class is recorded by the witness in `induced`. -/
theorem fixed_mod_ambient {b : B} (h : quotient f b ∈ twists f) (g : Gal(AlgebraicClosure F/F)) :
    quotient f (B.ρ g b) = quotient f b := by
  obtain ⟨z, _, hz⟩ := (mem_twists f b).mp h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨val A z g, (val_push f z g).symm.trans (by rw [hz, val_boundary])⟩

/-- The image criterion on cohomology classes. The witness `x` belongs
to the absolute localization kernel in continuous Galois cohomology. -/
theorem nonempty_iff (a : cocycles B 1) : (lifts f a).Nonempty ↔
    ∃ x ∈ absoluteSha (PlaceEmbeddings.standard F) A 1,
      coeffMap f 1 x = cohomologyπ B 1 a := by
  constructor
  · rintro ⟨_, b, ⟨z, hz, he⟩, rfl⟩
    refine ⟨cohomologyπ A 1 z, hz, ?_⟩
    rw [cohomologyMap_cohomologyπ]
    change cohomologyπ B 1 (push f z) = _
    rw [he, map_sub, (class_zero B _).mpr ⟨b, rfl⟩, sub_zero]
  · rintro ⟨x, hx, he⟩
    obtain ⟨z, rfl⟩ := cohomologyπ_surjective A 1 x
    rw [cohomologyMap_cohomologyπ] at he
    have h0 : cohomologyπ B 1 (a - push f z) = 0 := by rw [map_sub, ← he]; exact sub_self _
    obtain ⟨b, hb⟩ := (class_zero B _).mp h0
    exact ⟨_, b, ⟨z, hx, by rw [hb, sub_sub_cancel]⟩, rfl⟩

/-- A nonempty fibre, before dividing by isomorphisms of data, is a
coset of the translation subgroup. -/
theorem mem_lifts_iff_sub {a : cocycles B 1} {x : B ⧸ ambient f} (hx : x ∈ lifts f a)
    (y : B ⧸ ambient f) : y ∈ lifts f a ↔ y - x ∈ twists f := by
  obtain ⟨b, hb, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (ambient f) y
  change quotient f c ∈ lifts f a ↔ quotient f c - quotient f b ∈ twists f
  rw [mem_lifts, ← map_sub, mem_twists, map_sub]
  constructor
  · intro hc
    have h := (induced f).sub_mem hb hc
    rwa [sub_sub_sub_cancel_left] at h
  · intro h
    have hm := (induced f).sub_mem hb h
    rwa [sub_sub_sub_cancel_right] at hm

/-- Changing the representative of the descended cocycle translates
the lift set by the same element in the quotient. -/
theorem change_representative (a : cocycles B 1) (b : B) (x : B ⧸ ambient f) :
    x + quotient f b ∈ lifts f (a + boundary B b) ↔ x ∈ lifts f a := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (ambient f) x
  change quotient f c + quotient f b ∈ _ ↔ quotient f c ∈ _
  rw [← map_add, mem_lifts, mem_lifts, map_add, add_sub_add_right_eq_sub]

open Coefficient Langlands.Stabilization.Descent

/-- Specialization to the complex points of dual centres, with the
localization kernels occurring in the two Tamagawa factors. -/
theorem centre_criterion {X M : Type} [AddCommGroup X] [AddCommGroup M]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X)
    (σ : Representation ℤ Gal(AlgebraicClosure F/F) M)
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
    (hσ : IsOpen (σ.ker : Set Gal(AlgebraicClosure F/F)))
    (p : X →ₗ[ℤ] M) (hp : ∀ g x, p (ρ g x) = σ g (p x)) :
    letI := centreRep_smooth ρ hρ
    letI := centreRep_smooth σ hσ
    ∀ (a : cocycles (centreRep ρ) 1) (y : kerOne ρ hρ), cohomologyπ _ 1 a = y.val →
      ((lifts (dualCharacterMap ρ σ p hp) a).Nonempty ↔
        ∃ x : kerOne σ hσ, coeffMap (dualCharacterMap ρ σ p hp) 1 x.val = y.val) := by
  let := centreRep_smooth ρ hρ
  let := centreRep_smooth σ hσ
  intro a y hy
  rw [nonempty_iff, hy]
  exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩, fun ⟨x, he⟩ => ⟨x.val, x.property, he⟩⟩

end Langlands.Stabilization.Geometric.Descent.Parameter
