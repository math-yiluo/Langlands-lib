import Langlands.Endoscopy.ECR.OrdinaryLoss
import Langlands.Representation.Classification.SegmentCenterExponent
import Langlands.Representation.Classification.SegmentLinkageOrientationProof
import Langlands.Representation.Classification.UnlinkedSegmentHeadProduct
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction
import Langlands.Representation.Classification.TwoFactorProductConstituentCommutativityProof
import Mathlib.Algebra.Order.Group.Multiset

/-! # Symmetric Jacquet support for segments of a common center -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear PadicField.TopologicalData EndpointProduct OrdinarySelection
open Langlands.Classification Langlands.Classification.SegmentCenter
open scoped Classical
universe u v w r
variable {d m n p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}

section Combinatorics
variable {T : E.TopologicalData} {Δ Γ : T.Segment.{w,v}} {e : ℝ} {a : T.Multisegment.{w,v}}

/-- All the segments have the same real center exponent. -/
def CommonCenter (a : T.Multisegment.{w,v}) (e : ℝ) : Prop := ∀ Δ ∈ a, HasCenter Δ e

theorem CommonCenter.unlinked (ha : CommonCenter a e) : a.IsUnlinked := by
  intro Δ hΔ Γ hΓ h
  rcases h.precedes_or_precedes with h | h
  · exact (ha Δ hΔ).not_precedes_of_lt (ha Γ hΓ) (by linarith) h
  · exact (ha Γ hΓ).not_precedes_of_lt (ha Δ hΔ) (by linarith) h

private theorem segment_ext (hb : Γ.base = Δ.base) (hl : Γ.length = Δ.length) : Γ = Δ := by
  cases Γ
  cases Δ
  congr

/-- At a fixed center the base determines the length. -/
theorem eq_of_base_of_center (hΓ : HasCenter Γ e) (hΔ : HasCenter Δ e)
    (h : Γ.base = Δ.base) : Γ = Δ := by
  apply segment_ext h
  unfold HasCenter at hΓ hΔ
  rw [h] at hΓ
  have hx := Δ.base.strictAnti_scalarUniformizerNorm_twist.injective (hΓ.trans hΔ.symm)
  exact_mod_cast (show (Γ.length : ℝ) = Δ.length by linarith)

private theorem center_from_last (h : HasCenter Δ e) :
    (Δ.last.twist (-((Δ.length : ℝ) - 1) / 2 - e)).scalarUniformizerNorm = 1 := by
  rw [Segment.last,Segment.member,CuspidalDatum.twist_twist,Nat.cast_sub Δ.length_pos,
    Nat.cast_one, show -((Δ.length : ℝ) - 1) / 2 - e + (Δ.length - 1 : ℝ) =
      (Δ.length - 1 : ℝ) / 2 - e by ring]
  exact h

/-- At a fixed center the last member also determines the segment. -/
theorem eq_of_last_of_center (hΓ : HasCenter Γ e) (hΔ : HasCenter Δ e)
    (h : Γ.last = Δ.last) : Γ = Δ := by
  have h₁ := center_from_last hΓ
  rw [h] at h₁
  have hx := Δ.last.strictAnti_scalarUniformizerNorm_twist.injective
    (h₁.trans (center_from_last hΔ).symm)
  have hl : Γ.length = Δ.length := by
    exact_mod_cast (show (Γ.length : ℝ) = Δ.length by linarith)
  apply segment_ext _ hl
  rw [Segment.last,Segment.member,Segment.last,Segment.member,hl] at h
  have hb := congrArg (fun c : T.CuspidalDatum.{w,v} => c.twist (-((Δ.length - 1 : ℕ) : ℝ))) h
  simpa only [CuspidalDatum.twist_twist,neg_add_cancel,CuspidalDatum.twist_zero] using hb

theorem CommonCenter.interior (hΔ : HasCenter Δ e) (hl : 1 < Δ.length) :
    CommonCenter (interiorOf Δ hl) e := by
  intro Γ hΓ
  unfold interiorOf at hΓ
  split at hΓ
  · rename_i ht
    obtain rfl := Multiset.mem_singleton.mp hΓ
    change ((Δ.base.twist ((1 : ℕ) : ℝ)).twist
      ((((Δ.length - 1 - 1 : ℕ) : ℝ) - 1) / 2 - e)).scalarUniformizerNorm = 1
    rw [CuspidalDatum.twist_twist,Nat.cast_sub (by omega : 1 ≤ Δ.length - 1),
      Nat.cast_sub (by omega : 1 ≤ Δ.length),Nat.cast_one,
      show ((Δ.length : ℝ) - 1 - 1 - 1) / 2 - e + 1 = (Δ.length - 1 : ℝ) / 2 - e by ring]
    exact hΔ
  · simp at hΓ

/-- Replace every copy of the specified segment by its open interior. -/
def trimCopies (a : T.Multisegment.{w,v}) (Δ : T.Segment.{w,v}) (hl : 1 < Δ.length) :
    T.Multisegment.{w,v} := a.filter (· ≠ Δ) + a.count Δ • interiorOf Δ hl

theorem CommonCenter.trim (ha : CommonCenter a e) (hΔ : HasCenter Δ e) (hl : 1 < Δ.length) :
    CommonCenter (trimCopies a Δ hl) e := by
  intro Γ hΓ
  rcases Multiset.mem_add.mp hΓ with h | h
  · exact ha Γ (Multiset.mem_filter.mp h).1
  · exact CommonCenter.interior hΔ hl Γ (Multiset.mem_of_mem_nsmul h)

theorem CommonCenter.avoid (ha : CommonCenter a e) (hΔ : HasCenter Δ e) :
    ∀ Γ ∈ a.filter (· ≠ Δ), Γ.last ≠ Δ.last ∧ Γ.base ≠ Δ.base := by
  intro Γ hΓ
  obtain ⟨h,hne⟩ := Multiset.mem_filter.mp hΓ
  exact ⟨fun x => hne (eq_of_last_of_center (ha Γ h) hΔ x),
    fun x => hne (eq_of_base_of_center (ha Γ h) hΔ x)⟩

theorem split_copies (a : T.Multisegment.{w,v}) (Δ : T.Segment.{w,v}) :
    a = a.filter (· ≠ Δ) + a.count Δ • ({Δ} : T.Multisegment.{w,v}) := by
  rw [Multiset.nsmul_singleton,← Multiset.filter_eq',add_comm]
  exact (Multiset.filter_add_not (· = Δ) a).symm

end Combinatorics

variable [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
local notation "𝒟" => ({} : E.TopologicalData)

/-- An actual simple object in every rank, including the empty product. -/
def simpleHeadProduct (B : (𝒟).SegmentProductDatum.{max v w,v} n) (hb : B.HasSegmentHeads)
    (hu : B.multisegment.IsUnlinked) : Simple.{v,max v w} (GeneralLinear n E.Carrier) := by
  have hi : B.induced.IsIrreducible := by
    cases n with
    | zero =>
      exact rankZeroNormalizedProduct_isIrreducible E 𝒟 B.shape
        (fun i => (B.blocks i).representation)
    | succ n =>
      obtain ⟨ψ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter E.Carrier
      exact unlinkedSegmentHeadProduct_isIrreducible 𝒟 ψ B hb hu
  exact ⟨B.induced,hi,TwoFactorCommutativity.isAdmissible_of_isIrreducible E 𝒟
    B.induced.representation B.induced.isSmooth hi⟩

theorem simpleHeadProduct_class (B : (𝒟).SegmentProductDatum.{max v w,v} n) (hb : B.HasSegmentHeads)
    (hu : B.multisegment.IsUnlinked) :
    simpleClass (simpleHeadProduct B hb hu) = headProductClass.{v,w} B hb := rfl

variable {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (hd : 0 < d)
    {Δ : ({} : E.TopologicalData).Segment.{max v w,v}} (he : Endpoints (E := E) σ τ Δ)

include hσ hc ha hi he in
/-- The multiplicity is read directly from the input multisegment. -/
theorem centered_expansion {e : ℝ} (hΔ : HasCenter Δ e) (hl : 1 < Δ.length)
    (B : (𝒟).SegmentProductDatum.{max v w,v} n) (hb : B.HasSegmentHeads)
    (C : (𝒟).SegmentProductDatum.{max v w,v} m) (ht : C.HasSegmentHeads)
    (hB : CommonCenter B.multisegment e) (hC : C.multisegment = trimCopies B.multisegment Δ hl) :
    EndpointExpansion (E := E) (n := n) (m := m) σ τ hd (B.multisegment.count Δ)
      (simpleClass (simpleHeadProduct B hb hB.unlinked))
      (simpleClass (simpleHeadProduct C ht (hC.symm ▸ (hB.trim hΔ hl).unlinked))) := by
  rw [simpleHeadProduct_class,simpleHeadProduct_class]
  exact headProduct_expansion.{u,v,w,r} σ hσ hc τ ha hi hd he hl _ _ (hB.avoid hΔ)
    B hb C ht (split_copies B.multisegment Δ) hC

end Langlands.Endoscopy.ECR.SymmetricBlocks
