import Langlands.Stabilization.Geometric.Descent.UnipotentTransferRows
import Langlands.Stabilization.Geometric.UnipotentToralImages
import Langlands.Stabilization.Geometric.StableLeviTests

/-! # Stable sources of the unipotent transfer rows -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.UnipotentSource

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {P : CoefficientSystem.{u,v,w,r} F}
    {W : P.Resolved} (A : CoefficientCase.{u,v,w,r} F)

/-- Keep each proper auxiliary pair and its image, or a stable elliptic
coordinate of the distinguished group in the quasi-split case. -/
abbrev Index :=
  {x : A.C.proper.Fibre (A.ζ.identityPart A.V) // x.val.1 ∈ A.C.lowerEll ∧
    (A.C.proper.aux x.val.1.1).basis.admissibleΔE x.val.1.2.val} ⊕
  {y : A.D.delta (A.ζ.identityPart A.V) // A.G.toMultipleGroup.IsQuasiSplit ∧
    (⟨A.ζ.identityPart A.V, y⟩ : A.D.ΔE) ∈ A.C.Δell}

variable {A} (hA : A ∈ W.cases)

/-- The source uses the actual smaller problem chosen by the recursion. -/
def label (hA : A ∈ W.cases) : Index A → StableLeviLabel.{u,v,w,r} F A.V
  | .inl x =>
    { B := A.auxiliary x.val.val.1.1 ((W.lowerFamilies hA).C x.val.val.1.1)
      places := rfl
      quasi := (A.C.proper.aux x.val.val.1.1).quasiSplit
      δ := x.val.val.1.2
      elliptic := ((W.lowerFamilies hA).uses _ _).1.mp x.property.1
      admissible := x.property.2 }
  | .inr y =>
    { B := A
      places := rfl
      quasi := y.property.1
      δ := ⟨⟨A.ζ.identityPart A.V, y.val⟩, y.property.2.2⟩
      elliptic := y.property.2
      admissible := A.D.admissibleΔE_of_identity _ (A.ζ.existsUnique_unipotentPart A.V).exists.choose_spec }

theorem label_mem (i : Index A) : (label hA i).B ∈ W.cases := by
  cases i with
  | inl x => exact W.auxiliary_mem hA x.val.val.1.1
  | inr _ => exact hA

theorem label_unipotent (ht : ∀ e, (A.C.proper.aux e).ToralImages) (i : Index A) :
    (label hA i).δ.val ∈ (label hA i).B.D.Δunip := by
  refine ⟨((label hA i).B.D.mem_ΔEunipSupport_iff_part _).mpr ?_, (label hA i).δ.property⟩
  cases i with
  | inl x =>
    exact ((ht x.val.val.1.1).preservesIdentity _ _ x.val.property).mpr
      (A.ζ.existsUnique_unipotentPart A.V).exists.choose_spec
  | inr _ => exact (A.ζ.existsUnique_unipotentPart A.V).exists.choose_spec

/-- Image on the extended basis, independent of any vanishing coefficients. -/
def image : Index A → A.D.ΔE
  | .inl x => ⟨A.ζ.identityPart A.V, x.val.val.2⟩
  | .inr y => ⟨A.ζ.identityPart A.V, y.val⟩

def weight : Index A → ℂ
  | .inl x => A.C.weight x.val
  | .inr _ => 1

private theorem proper_coeff (x : A.C.proper.Fibre (A.ζ.identityPart A.V))
    (hx : x.val.1 ∈ A.C.lowerEll ∧ (A.C.proper.aux x.val.1.1).basis.admissibleΔE x.val.1.2.val) :
    A.C.lower elliptic x.val.1 = (label hA (.inl ⟨x,hx⟩)).coeff := by
  rw [((W.lowerFamilies hA).uses x.val.1.1 x.val.1.2).2.2, ite_eq_left hx.2]
  rfl

variable (hc : A.C.EllipticComparison)

/-- The residual support is stable by comparison on this group. In a
noncentral descent this is the strictly smaller descendant group. -/
def index (hA : A ∈ W.cases) (hc : A.C.EllipticComparison) : A.C.UnipotentRow → Index A
  | .inl x => .inl ⟨x.val, (W.elliptic hA).2 _ (Finsupp.mem_support_iff.mp x.property)⟩
  | .inr y => .inr ⟨y.val, by
      have hy := y.property
      unfold CoefficientFamilies.unipotentResidual at hy
      split at hy
      next hq =>
        refine ⟨hq, ?_⟩
        by_contra hn
        exact (Finsupp.mem_support_iff.mp hy) (hc.2 hq _ (A.C.unipotentLabel_elliptic
          (W.elliptic hA) (.inr y)) (A.D.admissibleΔE_of_identity _
            (A.ζ.existsUnique_unipotentPart A.V).exists.choose_spec) hn)
      next => exact (Finset.notMem_empty _ hy).elim⟩

theorem index_injective : Function.Injective (index hA hc) := by
  rintro (x|x) (y|y) h
  · have he := congrArg Subtype.val (Sum.inl.inj h)
    exact congrArg Sum.inl (Subtype.ext he)
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · have he := congrArg Subtype.val (Sum.inr.inj h)
    exact congrArg Sum.inr (Subtype.ext he)

theorem image_index (x : A.C.UnipotentRow) : image (index hA hc x) = A.C.unipotentLabel x := by
  cases x <;> rfl

theorem unipotentCoeff (x : A.C.UnipotentRow) :
    A.C.unipotentCoeff x = weight (index hA hc x) * (label hA (index hA hc x)).coeff := by
  cases x with
  | inl x => exact congrArg (A.C.weight x.val * ·) (proper_coeff hA x.val _)
  | inr y => exact (one_mul _).symm

theorem range_index : Set.range (index hA hc) = Function.support (fun i => (label hA i).coeff) := by
  ext i
  rw [Function.mem_support]
  constructor
  · rintro ⟨x|y, rfl⟩
    · rw [index, ← proper_coeff]
      exact Finsupp.mem_support_iff.mp x.property
    · have hy := y.property
      unfold CoefficientFamilies.unipotentResidual at hy
      split at hy
      · exact Finsupp.mem_support_iff.mp hy
      · exact (Finset.notMem_empty _ hy).elim
  · cases i with
    | inl x =>
      rw [← proper_coeff]
      exact fun hx => ⟨.inl ⟨x.val, Finsupp.mem_support_iff.mpr hx⟩, rfl⟩
    | inr y =>
      intro hy
      have hm : y.val ∈ A.C.unipotentResidual := by
        rw [CoefficientFamilies.unipotentResidual, ite_eq_left y.property.1]
        exact Finsupp.mem_support_iff.mpr hy
      exact ⟨.inr ⟨y.val, hm⟩, rfl⟩

include hc in
theorem finite : (Function.support fun i => (label hA i).coeff).Finite := by
  rw [← range_index hA hc]
  exact Set.finite_range _

include hc in
/-- Extend by zero to all source occurrences, preserving each proper preimage. -/
theorem sum (f : A.D.ΔE → ℂ) :
    ∑ x, A.C.unipotentCoeff x * f (A.C.unipotentLabel x) =
      ∑ᶠ i : Index A, weight i * (label hA i).coeff * f (image i) := by
  let g := fun i : Index A => weight i * (label hA i).coeff * f (image i)
  have hs : Function.support g ⊆ ↑(Finset.univ.image (index hA hc)) := by
    intro i hi
    have hh : i ∈ Function.support (fun j => (label hA j).coeff) :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hi)
    rw [← range_index hA hc] at hh
    obtain ⟨x, rfl⟩ := hh
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  rw [finsum_eq_sum_of_support_subset g hs, Finset.sum_image (index_injective hA hc).injOn]
  exact Finset.sum_congr rfl fun x _ => by rw [unipotentCoeff hA hc x, ← image_index hA hc x]

end Langlands.Stabilization.Geometric.Descent.UnipotentSource
