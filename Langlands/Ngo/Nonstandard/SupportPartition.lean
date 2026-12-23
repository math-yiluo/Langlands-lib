import Langlands.Ngo.Nonstandard.GenericRows
import Langlands.Ngo.Support.SupportRowLayers

/-! # The partition on the ambient base and on a pointed chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 30000] adicDerived

section Orthogonal
variable {E : Type*} [Category* E] [Abelian E] {A B D : E} {P Q : E → Prop}

/-- Disjoint classes of simple factors give orthogonal projectors. -/
theorem ProjectsSimples.orthogonal {s : Retract B A} {r : Retract D A}
    (hs : ProjectsSimples P (s.r ≫ s.i)) (hr : ProjectsSimples Q (r.r ≫ r.i))
    (len : LengthInduction E) (sp : SplitSubobjects A) (dis : ∀ T, P T → ¬ Q T) :
    s.i ≫ r.r = 0 := by
  apply (sp.of_mono s.i).hom_ext len
  intro T ht i
  rw [comp_zero]
  by_cases hi : i = 0
  · rw [hi, zero_comp]
  have := mono_of_nonzero_from_simple hi
  have hz := (hr T ht (i ≫ s.i)).2 (dis T (hs.of_mono i))
  apply (cancel_mono r.i).mp
  rw [zero_comp, Category.assoc, Category.assoc]
  exact (Category.assoc i s.i _).symm.trans hz

end Orthogonal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {A C : Db ℓ X} {j : U ⟶ X} {K : Type u} [Field K]

/-- The entire family of occurring supports, prior to restriction to an open. -/
abbrev allSupports (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) : Set (Set X) :=
  meetingSupports h C (𝟙 X)

/-- The ambient support corresponding to a support meeting the open. -/
def ambientSupport (i : meetingSupports h C j) : allSupports h C :=
  ⟨i.val, i.property.1, by
    obtain ⟨x, hx, _⟩ := i.property.2
    exact ⟨x, hx, x, rfl⟩⟩

/-- No terms are lost from the strict upper interval by restricting to the
open. In both directions the underlying closed subsets are unchanged. -/
def largerSupportsEquiv (i : meetingSupports h C j) :
    {t : meetingSupports h C j // i < t} ≃o {t : allSupports h C // ambientSupport i < t} where
  toFun t := ⟨ambientSupport t.val, t.property⟩
  invFun t := ⟨⟨t.val.val, t.val.property.1, by
    obtain ⟨x, hx, hxj⟩ := i.property.2
    exact ⟨x, (le_of_lt t.property) hx, hxj⟩⟩, t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The summands for all supports give an orthogonal partition of the
whole perverse degree, including the summands disjoint from the open. -/
theorem perversePartition_of_summands [Fintype (allSupports h C)]
    (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a]
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A)
    {S : allSupports h C → ℤ → Heart ℓ X}
    {s : ∀ t n, Retract (S t n) ((perverseCohomology ℓ X h n).obj C)}
    (hs : ∀ t, IsSupportSummand h C t.val (S t) (s t)) : PerversePartition ℓ s := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  have len := finiteLength K hK ℓ hne X a
  have sp := splitSubobjects_of_degrees len degrees c
  constructor
  · intro n
    apply (sp n).hom_ext len
    intro T ht i
    rw [Category.comp_id]
    by_cases hi : i = 0
    · rw [hi, zero_comp]
    let : Simple T := ht
    have := mono_of_nonzero_from_simple hi
    have occ : (supportOccurrences ℓ h C (closedSupport ℓ T.obj)).Nonempty :=
      ⟨n, T, ⟨ht, T, i, 𝟙 _, inferInstance, inferInstance⟩, rfl⟩
    obtain ⟨x, hx⟩ := (simpleSupport K hK ℓ hne X a T).2 ht |>.nonempty
    let t : allSupports h C := ⟨closedSupport ℓ T.obj, occ, x, hx, x, rfl⟩
    rw [Preadditive.comp_sum, Finset.sum_eq_single t]
    · exact (hs t n T ht i).1 rfl
    · intro w _ hw
      exact (hs w n T ht i).2 fun e => hw (Subtype.ext e.symm)
    · simp
  · intro n t w htw
    exact (hs t n).orthogonal (hs w n) len (sp n) fun T ht hw =>
      htw (Subtype.ext (ht.symm.trans hw))

/-- A finite support partition for the ambient base, suitable for the
support row layers before specializing to a point in the open. -/
theorem exists_supportPartition (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a]
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A) :
    ∃ (_ : Fintype (allSupports h C)) (S : allSupports h C → ℤ → Heart ℓ X)
      (s : ∀ t n, Retract (S t n) ((perverseCohomology ℓ X h n).obj C)),
      (∀ t, IsSupportSummand h C t.val (S t) (s t)) ∧ PerversePartition ℓ s := by
  let : Fintype (allSupports h C) := (finite_meetingSupports hK hne a h C (𝟙 X)).fintype
  obtain ⟨F, u, hu⟩ := exists_supportSummands (finiteLength K hK ℓ hne X a) degrees c
  refine ⟨inferInstance, fun t => F t.val, fun t => u t.val, fun t => hu t.val, ?_⟩
  exact perversePartition_of_summands hK hne a degrees c (fun t => hu t.val)

end Langlands.Ngo.Nonstandard
