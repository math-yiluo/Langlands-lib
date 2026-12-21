import Langlands.Endoscopy.CoTempered.MixedPairModels

/-! # Opposite induction for the mixed block with a residual factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open GeneralLinear Langlands.Classification Langlands.Derivative
open Aubert.ActualCutComplex TwistedAubert TwistedAubert.GLComplex
open Langlands.LocalFactor CommonClosure PadicField.TopologicalData
open Langlands.Classification.SegmentCenter Langlands.Classification.SpehPair
universe u v
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {a b n e i j k l : ℕ}
    {A X : MixedSign.Space.{u,max u v} F E b} {P Y : MixedSign.Space.{u,max u v} F E a}

/-- The residual factor on the right, before applying the terminal functor. -/
abbrev rightModel (f : b+a = n) (A : MixedSign.Space.{u,max u v} F E b)
    (P : MixedSign.Space.{u,max u v} F E a) :=
  letI := (fieldData F E).topology
  (generalLinearRankCast (fieldData F E) f).obj
    (((fieldData F E).binaryNormalizedProductFunctor b a).obj (A,P))

/-- The two directions for the middle term of the family. -/
theorem presentedFamily (op : TerminalProductStatement.{u,v}) (ha : 0 < a) (hb : 0 < b)
    (h : a+b = n) (f : b+a = n) (s : PresentedDual.{u,v} (fieldData F E) A X i j)
    (t : PresentedDual.{u,v} (fieldData F E) P Y k l) :
    DualPair.{u,v} (fieldData F E) (rightModel f A P) (pairModel ha hb h Y X 0 0)
      (i+k+1) (l+j+1) := by
  let := (fieldData F E).topology
  have z := s.product t op hb ha f h
  apply PresentedDual.dualPair (ha := by omega)
  exact z.equiv (Representation.Equiv.refl _) (pairModelZeroEquiv ha hb h Y X).symm

/-- Only the forward direction is required on the diagonal submodule. -/
theorem dualFamily (op : TerminalProductStatement.{u,v}) (ha : 0 < a) (hb : 0 < b)
    (h : a+b = n) (f : b+a = n) (sA : SupportAt.{u,v} (fieldData F E) A i)
    (sP : SupportAt.{u,v} (fieldData F E) P k) (eA : DualAt.{u,v} (fieldData F E) A X i)
    (eP : DualAt.{u,v} (fieldData F E) P Y k) :
    DualAt.{u,v} (fieldData F E) (rightModel f A P) (pairModel ha hb h Y X 0 0) (i+k+1) := by
  let := (fieldData F E).topology
  have z := DualAt.productCast.{u,v} (D := fieldData F E) (A := A) (B := P) (X := X) (Y := Y)
    op hb ha f h sA sP eA eP
  exact z.equiv (pairModelZeroEquiv ha hb h Y X).symm

variable (Γ : (fieldData F E).Segment.{max u v,u})
    (γ : MixedSign.Space.{u,max u v} F E Γ.degree)
    {R : MixedSign.Space.{u,max u v} F E (2 * Γ.degree)}
    {M : (fieldData F E).Multisegment.{max u v,u}}

/-- The degree after induction includes the cut between the two factors. -/
theorem degreeFamily (ha : 0 < a) (hP : M.IsLanglandsHead P) :
    supportDegree (M + spehSegmentMultisegment Γ 2) =
      supportDegree (spehSegmentMultisegment Γ 2) + supportDegree M + 1 := by
  have h := (SupportAt.standard.{u,v} ha (isStandardQuotient_of_isLanglandsHead hP)).2
  rw [supportDegree_family, supportDegree_pair, supportDegree]
  have := Γ.length_pos
  omega

/-- The prescribed family model is standard on the original side. -/
theorem standardFamily (hc : HasCenter Γ 0) (hγ : (fieldData F E).IsSegmentHead Γ γ)
    (hR : (spehSegmentMultisegment Γ 2).IsLanglandsHead R)
    (ha : 0 < a) (hP : M.IsLanglandsHead P) (hM : ∀ B ∈ M, HasCenter B 0)
    (m : 2 * Γ.degree = b) (f : b+a = n) : letI := (fieldData F E).topology
    IsStandardQuotient (M + spehSegmentMultisegment Γ 2)
      (rightModel f ((generalLinearRankCast (fieldData F E) m).obj (Diagonal.pair Γ γ).induced) P) := by
  subst n b
  exact Original.standard_right (Nat.mul_pos (by decide) Γ.degree_pos) ha hP hM hc
    (Diagonal.standard_pair Γ γ hγ hR)

/-- Induce the exact sequence in the ranks of the chosen row models. -/
def originalFamily (hc : HasCenter Γ 0) (hγ : (fieldData F E).IsSegmentHead Γ γ)
    (hR : (spehSegmentMultisegment Γ 2).IsLanglandsHead R)
    (ha : 0 < a) (hP : M.IsLanglandsHead P) (hM : ∀ B ∈ M, HasCenter B 0)
    (m : 2 * Γ.degree = b) (f : b+a = n)
    (s : Original.{u,v} (fieldData F E) (2 * Γ.degree) (Diagonal.datum Γ).induced
      (Diagonal.pair Γ γ).induced R) : letI := (fieldData F E).topology
    let C := generalLinearRankCast.{u,max u v} (fieldData F E) m
    Original.{u,v} (fieldData F E) n (rightModel f (C.obj (Diagonal.datum Γ).induced) P)
      (rightModel f (C.obj (Diagonal.pair Γ γ).induced) P) (rightModel f (C.obj R) P) := by
  subst n b
  exact Diagonal.rightFamily Γ γ hc hγ hR ha hP hM s

/-- Simultaneous family comparison of the middle term and its diagonal
subrepresentation, in the single degree of the standard module. -/
theorem familyModels (op : TerminalProductStatement.{u,v})
    (ha : 0 < a) (hb : 0 < b) (h : a+b = n) (f : b+a = n)
    (hP : M.IsLanglandsHead P)
    (t : PresentedDual.{u,v} (fieldData F E) P Y (supportDegree M) l)
    {U V W Q : MixedSign.Space.{u,max u v} F E b}
    (s : InputSequence.{u,v} (fieldData F E) b U V W)
    (x : DualAt.{u,v} (fieldData F E) U Q (supportDegree (spehSegmentMultisegment Γ 2)))
    (y : PresentedDual.{u,v} (fieldData F E) V X
      (supportDegree (spehSegmentMultisegment Γ 2)) j) :
    DualPair.{u,v} (fieldData F E) (rightModel f V P) (pairModel ha hb h Y X 0 0)
        (supportDegree (M + spehSegmentMultisegment Γ 2)) (l+j+1) ∧
      DualAt.{u,v} (fieldData F E) (rightModel f U P) (pairModel ha hb h Y Q 0 0)
        (supportDegree (M + spehSegmentMultisegment Γ 2)) := by
  rw [degreeFamily Γ ha hP]
  have hm := presentedFamily.{u,v} (F := F) (E := E) (A := V) (X := X) (P := P) (Y := Y)
    op ha hb h f y t
  have hx := dualFamily.{u,v} (F := F) (E := E) (A := U) (X := Q) (P := P) (Y := Y)
    op ha hb h f (s.supportLeft (y.source.support hb)) (t.source.support ha) x t.forward
  exact ⟨hm,hx⟩

end Langlands.Endoscopy.CoTempered.MixedOperators
