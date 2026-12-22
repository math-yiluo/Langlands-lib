import Langlands.Endoscopy.CoTempered.MixedBlockCenter
import Langlands.Endoscopy.CoTempered.MixedSymmetricTrace
import Langlands.Endoscopy.CoTempered.MixedMemberLabel
import Langlands.Endoscopy.CoTempered.MixedLabelReduction

/-! # Ordinary multisegment labels for the mixed GL rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Endoscopy.Classification Langlands.Classification
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence PadicField.TopologicalData BlockLift
open Langlands.Classification.SegmentCenter TwistedAubert.GLComplex
universe u t l
set_option maxHeartbeats 2400000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n : ℕ}

namespace ArtinBlock
variable (X : ArtinBlock.{u,t} F E)

/-- Replace the degree of the symmetric power, keeping the same geometric Weil factor. -/
def resize (d : ℕ) : ArtinBlock.{u,t} F E := {X with m := d}

/-- Compensate for the new degree so that the Weil character stays fixed. -/
def adjusted (d : ℕ) : LRep nonarchimedean (weilSubgroup F E) (X.resize d).rank :=
  twistL (artinPower F E ((X.m : ℝ)/2 - (d : ℝ)/2)) (X.resize d).rep

def weight (w : weilSubgroup F E) : ℂ := X.weilTrace w * ((artinNorm F E).half w : ℂ) ^ X.m

theorem character (w : weilSubgroup F E) (b : SL₂) :
    Matrix.trace (X.rep.val (w,b)).val = X.weight w * symChar X.m b := by
  rw [X.trace,weight,mul_assoc,← symChar_inv b]
  rfl

private theorem half_power (w : weilSubgroup F E) (d : ℕ) :
    ((artinNorm F E).half w : ℂ) ^ d = (((artinNorm F E).norm w ^ ((d : ℝ)/2) : ℝ) : ℂ) := by
  let ν := artinNorm F E
  change (Real.sqrt (ν.norm w) : ℂ) ^ d = _
  rw [Real.sqrt_eq_rpow,← Complex.ofReal_pow,← Real.rpow_mul_natCast (ν.positive w).le,
    show (1 / 2 : ℝ) * d = d / 2 by ring]

theorem adjusted_trace (d : ℕ) (w : weilSubgroup F E) (b : SL₂) :
    Matrix.trace ((X.adjusted d).val (w,b)).val = X.weight w * symChar d b := by
  rw [adjusted,trace_twistL_artinPower,character,weight,weight]
  let ν := artinNorm F E
  have hh : (artinPower F E ((X.m : ℝ)/2 - d/2) w : ℂ) * (ν.half w : ℂ) ^ d =
      (ν.half w : ℂ) ^ X.m := by
    rw [half_power,half_power]
    change ((ν.norm w ^ ((X.m : ℝ)/2 - d/2) : ℝ) : ℂ) * _ = _
    rw [← Complex.ofReal_mul,← Real.rpow_add (ν.positive w),sub_add_cancel]
  change _ * (X.weilTrace w * (ν.half w : ℂ) ^ d * symChar d b) = _
  rw [← hh]
  ring

variable (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))
    (h₀ : IsSupercuspidalCorrespondence _ c₀)

theorem adjusted_label (h₀ : IsSupercuspidalCorrespondence _ c₀) (d : ℕ) :
    artinLabel c₀ (X.adjusted d) = {((X.resize d).seg c₀).twist ((X.m : ℝ)/2 - d/2)} := by
  rw [adjusted,artinLabel_twist c₀ h₀ (X.resize d).pos,(X.resize d).label]
  simp only [Multisegment.twist]
  rfl

variable {A : ARep nonarchimedean (weilSubgroup F E) n} (s : Shape A)
    (hx : ∀ w b a, Matrix.trace (s.base.val ((w,b),a)).val = Matrix.trace (X.rep.val (w,b)).val)
include hx

theorem base_label : rowLabel c₀ s.base = {X.seg c₀} := by
  exact (artinLabel_congr c₀ (associatedArtinRep s.base) X.rep X.pos
    (fun w b => hx w b ((artinNorm F E).diagonal w))).trans (X.label c₀)

include h₀ in
theorem swap_label : rowLabel c₀ (swapRep s.base) = memberLabel (X.seg c₀) := by
  have hφ : artinLabel c₀ (X.adjusted 0) =
      {(fieldData F E).singletonSegment ((X.seg c₀).base.twist ((((X.m+1 : ℕ) : ℝ)-1)/2))} := by
    rw [X.adjusted_label c₀ h₀]
    simp only [Nat.cast_zero,zero_div,sub_zero,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rfl
  apply artinLabel_string c₀ h₀ (X.adjusted 0) (X.resize 0).pos
    (associatedArtinRep (swapRep s.base)) (X.m+1) _ hφ
  intro w b
  change Matrix.trace (s.base.val ((w,(artinNorm F E).diagonal w),b)).val = _
  rw [hx,X.character,symChar_diagonal,X.adjusted_trace,symChar_zero,mul_one]

private theorem diag_trace (w : weilSubgroup F E) (b : SL₂) :
    Matrix.trace ((associatedArtinRep (diagonalD A)).val (w,b)).val =
      X.weight w * (symChar X.m b * Matrix.trace b.val) := by
  change Matrix.trace (A.val ((w,b),b)).val = _
  rw [s.trace,hx,X.character,mul_assoc]
  rfl

include h₀ in
theorem diagonal_label : rowLabel c₀ (diagonalD A) = (Diagonal.datum (X.seg c₀)).multisegment := by
  have hw : artinLabel c₀ (X.adjusted (X.m+1)) = {Diagonal.wide (X.seg c₀)} := by
    rw [X.adjusted_label c₀ h₀,show (X.m : ℝ)/2 - ((X.m+1 : ℕ) : ℝ)/2 = -(1/2) by
      push_cast; ring]
    rfl
  rw [Diagonal.label,rowLabel]
  by_cases hm : X.m = 0
  · have he : Diagonal.narrow (X.seg c₀) = none := by
      have h : ¬1 < (X.seg c₀).length := by change ¬1 < X.m+1; omega
      rw [Diagonal.narrow,dite_eq_right h]
    rw [he]
    refine Eq.trans ?_ hw
    apply artinLabel_congr c₀ _ _ (X.resize (X.m+1)).pos
    intro w b
    rw [X.diag_trace s hx,X.adjusted_trace,hm,symChar_zero,one_mul,symChar_one]
  · let d : Fin 2 → ℕ := ![X.m+1,X.m-1]
    let Y := fun i => X.adjusted (d i)
    have ht (w : weilSubgroup F E) (b : SL₂) :
        Matrix.trace ((associatedArtinRep (diagonalD A)).val (w,b)).val =
          ∑ i, Matrix.trace ((Y i).val (w,b)).val := by
      rw [Fin.sum_univ_two,X.diag_trace s hx]
      change _ = Matrix.trace ((X.adjusted (X.m+1)).val (w,b)).val +
        Matrix.trace ((X.adjusted (X.m-1)).val (w,b)).val
      rw [X.adjusted_trace,X.adjusted_trace,← mul_add]
      have h := symChar_plane b (X.m-1)
      rw [show X.m-1+2 = X.m+1 by omega,show X.m-1+1 = X.m by omega] at h
      rw [h]
    rw [artinLabel_sum c₀ _ Y (fun i => (X.resize (d i)).pos) ht,Fin.sum_univ_two]
    change artinLabel c₀ (X.adjusted (X.m+1)) + artinLabel c₀ (X.adjusted (X.m-1)) = _
    have hl : 1 < (X.seg c₀).length := by change 1 < X.m+1; omega
    rw [hw,X.adjusted_label c₀ h₀,Diagonal.narrow,dite_eq_left hl,
      show (X.m : ℝ)/2 - ((X.m-1 : ℕ) : ℝ)/2 = 1/2 by
        rw [Nat.cast_sub (by omega : 1 ≤ X.m),Nat.cast_one]; ring]
    have hlen : X.m-1+1 = (X.seg c₀).length-1 := by change _ = X.m+1-1; omega
    have he : ((X.resize (X.m-1)).seg c₀).twist (1/2) =
        ⟨(X.seg c₀).base.twist (1/2),(X.seg c₀).length-1,by omega⟩ := by
      change (⟨(X.seg c₀).base.twist (1/2),X.m-1+1,Nat.succ_pos _⟩ :
        (fieldData F E).Segment.{max u l,u}) = _
      congr 1
    rw [he]
    rfl
end ArtinBlock

/-- The ordinary GL labels for the specified full correspondence. -/
theorem RowContext.labels (r : RowContext.{u,t,l} F E) : Nonempty r.Labels := by
  obtain ⟨c₀,h₀,hc⟩ := assemblyOfFull r.full
  refine ⟨⟨fun A => rowLabel c₀ A,?_,fun A => rowLabel_center c₀ h₀ A,?_⟩⟩
  · intro n d X hd x
    exact HasParameter.rowLabelHead c₀ x.parameter hc hd
  · intro a A s base
    obtain ⟨X,hx⟩ := s.baseBlock.{u,t}
    have hb := X.base_label c₀ s hx
    have hu := X.swap_label c₀ h₀ s hx
    have hd : (∑ _ : Fin 1, s.e) = (X.seg c₀).degree := by
      rw [Fintype.sum_unique,← memberLabel_degree,← hu]
      exact (artinLabel_degree c₀ (associatedArtinRep (swapRep s.base))).symm
    have hh := HasParameter.rowLabelHead c₀ base.parameter hc (fun _ => s.pos)
    rw [Fintype.sum_unique (fun _ : Fin 1 => rowLabel c₀ (swapRep s.base)),hu] at hh
    obtain ⟨g,hg⟩ := segmentRow_of_memberLabel (X.seg c₀) hd hh
    refine ⟨g,?_,?_,?_⟩
    · rw [hg]
      apply rowLabel_center c₀ h₀ s.base s.pos s.tempered
      erw [hb,Multiset.mem_singleton]
    · rw [SegmentRow.sourceLabel,hg]
      exact Shape.rowLabel_source c₀ h₀ s hb
    · rw [SegmentRow.diagonalLabel,hg]
      exact X.diagonal_label c₀ h₀ s hx

end Langlands.Endoscopy.CoTempered.MixedOperators
