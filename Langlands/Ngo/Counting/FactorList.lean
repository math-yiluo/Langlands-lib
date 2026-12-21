import Langlands.Ngo.Nonstandard.SplitExtension
import Langlands.Geometry.Perverse.PureConstituentsProof
import Mathlib.CategoryTheory.Skeletal

/-! # Finite lists of simple constituents in a length category -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace Langlands.Ngo.Counting
open Geometry.Perverse Nonstandard

variable {C : Type*} [Category* C] [Abelian C]

/-- A sum of representatives, allowing repeated isomorphism classes. -/
def factorSum : List (Skeleton C) → C
  | [] => 0
  | a :: l => (fromSkeleton C).obj a ⊞ factorSum l

def factorSumAppend (l t : List (Skeleton C)) :
    factorSum (l ++ t) ≅ factorSum l ⊞ factorSum t := by
  induction l with
  | nil => exact isoZeroBiprod (isZero_zero C)
  | cons a l ih =>
    exact biprod.mapIso (Iso.refl _) ih ≪≫ (biprod.associator _ _ _).symm

theorem factorSum_perm {l t : List (Skeleton C)} (h : l.Perm t) :
    Nonempty (factorSum l ≅ factorSum t) := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | cons _ _ ih => exact ⟨biprod.mapIso (Iso.refl _) ih.some⟩
  | swap a b l =>
    exact ⟨(biprod.associator _ _ _).symm ≪≫ biprod.mapIso (biprod.braiding _ _) (Iso.refl _) ≪≫
      biprod.associator _ _ _⟩
  | trans _ _ ih ik => exact ⟨ih.some ≪≫ ik.some⟩

/-- The given list accounts for a semisimplification of `K` and each class
has a simple representative satisfying `P`. -/
def FactorList (P : C → Prop) (K : C) (l : List (Skeleton C)) : Prop :=
  Semisimplification K (factorSum l) ∧
    ∀ x ∈ l, ∃ S : C, Simple S ∧ P S ∧ toSkeleton S = x

theorem exists_factorList (len : LengthInduction C) (P : C → Prop) (K : C)
    (hK : OnSimpleSubquotients P K) : ∃ l, FactorList P K l := by
  refine len.of_simple_subquotients (P := P) (fun M => ∃ l, FactorList P M l)
    ?_ ?_ ?_ ?_ K hK
  · intro M hM
    exact ⟨[], (Semisimplification.zero hM).iso (Iso.refl _) hM.isoZero, by simp⟩
  · intro M hM h
    refine ⟨[toSkeleton M], (Semisimplification.simple hM).iso (Iso.refl _)
      ((fromSkeletonToSkeletonIso M).symm ≪≫ isoBiprodZero (isZero_zero C)), ?_⟩
    intro x hx
    exact ⟨M, hM, h, (List.mem_singleton.mp hx).symm⟩
  · rintro M N e ⟨l, hl, hp⟩
    exact ⟨l, hl.iso e (Iso.refl _), hp⟩
  · rintro S hs ⟨l, hl, hp⟩ ⟨t, ht, hq⟩
    have h := Semisimplification.split hs
      (ShortComplex.Splitting.ofHasBinaryBiproduct (factorSum l) (factorSum t)) hl ht
    refine ⟨l ++ t, h.iso (Iso.refl _) (factorSumAppend l t).symm, ?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (hp x) (hq x)

variable {P Q : C → Prop} {K L : C} {l t : List (Skeleton C)}

theorem FactorList.common (h : FactorList P K l) (g : FactorList Q L t) (e : l.Perm t) :
    CommonSemisimplification K L :=
  ⟨factorSum t, h.1.iso (Iso.refl _) (factorSum_perm e).some, g.1⟩

theorem FactorList.sum_eq (h : FactorList P K l) {A : Type*} [AddCommGroup A]
    (χ : C → A) (hi : ∀ {M N : C}, (M ≅ N) → χ M = χ N)
    (he : ∀ S : ShortComplex C, S.ShortExact → χ S.X₂ = χ S.X₁ + χ S.X₃) :
    χ K = (l.map fun a => χ ((fromSkeleton C).obj a)).sum := by
  have add (M N : C) : χ (M ⊞ N) = χ M + χ N :=
    he _ (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact
  have hz : χ (0 : C) = 0 := by
    have heq := (hi (isoBiprodZero (X := (0 : C)) (Y := (0 : C)) (isZero_zero C))).trans (add 0 0)
    exact (add_left_cancel ((add_zero _).trans heq)).symm
  rw [h.1.invariant χ hi he]
  clear h
  induction l with
  | nil => exact hz
  | cons x l ih => simp only [factorSum, add, ih, List.map_cons, List.sum_cons]

end Langlands.Ngo.Counting
