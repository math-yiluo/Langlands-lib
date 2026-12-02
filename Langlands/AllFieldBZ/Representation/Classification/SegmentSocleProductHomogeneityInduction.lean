import Langlands.AllFieldBZ.Representation.Derivative.RestrictedProductLevel
import Langlands.AllFieldBZ.Representation.Derivative.RestrictionBridge
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductSplit
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHomogeneityStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleDerivativeStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductOrderedAssembly

/-!
# The induction on the number of segments

Zelevinsky's proof of Theorem 6.2 (6.3) is an induction on the number of
segments. One segment: the restriction of `⟨Δ⟩` has a single nonzero
derivative order (Ze80 3.5), so it is homogeneous. Several segments: split
off the first segment, `π = ⟨Δ_1⟩ × π°`, and apply the restricted-product
step with the homogeneity of `π°|P` (induction) and of the left mixed product
(Ze80 5.3, the hypothesis `hH`). The second case of 6.3 is an explicit
hypothesis here.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification.SegmentSocleProductHomogeneityInduction

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open Langlands.HarmonicAnalysis
open LevelCalculus MirabolicProductRestriction SegmentProductSplit

universe uF uV

variable {F : LocalFieldPackage.{uF}}

section Bridges

variable (T : F.TopologicalData) (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)

/-- A positive-order derivative commutes with transport to the mirabolic
restriction of the same ambient rank. -/
theorem generalLinearDerivative_obj_eq_cast {a n k : ℕ} (ha : a = n + 1) (hk : k ≤ a)
    (hk' : 0 < k ∧ k ≤ n + 1) (h : a - k = n + 1 - k) :
    letI := T.topology
    ∀ A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier),
      (generalLinearRankCast T h).obj ((generalLinearDerivative T ψ a k hk).obj A) =
        (mirabolicDerivativeOfOrder T ψ n k hk').obj
          ((generalLinearRestriction T n).obj ((generalLinearRankCast T ha).obj A)) := by
  subst ha
  obtain _ | j := k
  · exact absurd hk'.1 (Nat.lt_irrefl 0)
  · intro A
    exact RestrictionBridge.generalLinearDerivative_succ_obj_eq T ψ hk hk' A

theorem nontrivial_generalLinearDerivative_iff {a n k : ℕ} (ha : a = n + 1) (hk : k ≤ a)
    (hpos : 0 < k) :
    letI := T.topology
    ∀ A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier),
      Nontrivial ((generalLinearDerivative T ψ a k hk).obj A) ↔
        HasNonzeroDerivative T ψ
          ((generalLinearRestriction T n).obj ((generalLinearRankCast T ha).obj A)) k := by
  intro A
  have hk' : 0 < k ∧ k ≤ n + 1 := ⟨hpos, by omega⟩
  rw [hasNonzeroDerivative_iff T ψ hk', ← generalLinearDerivative_obj_eq_cast T ψ ha hk hk'
    (by omega) A]
  exact (RestrictionBridge.nontrivial_generalLinearRankCast_iff T _ _).symm

/-- If a representation of `GL_a` has nonzero positive-order derivatives only
in order `c`, the restriction of any isomorphic transport has nonzero
derivatives only in order `c`. -/
theorem single_order_of_iso {a N : ℕ} (c : ℕ) (h : a = N + 1) :
    letI := T.topology
    ∀ (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier))
      (X : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (N + 1) F.Carrier)),
      (X ≅ (generalLinearRankCast T h).obj A) →
      (∀ (k : ℕ) (hk : k ≤ a), 0 < k → k ≠ c →
        Subsingleton ((generalLinearDerivative T ψ a k hk).obj A)) →
      ∀ j, HasNonzeroDerivative T ψ ((generalLinearRestriction T N).obj X) j → j = c := by
  let _ := T.topology
  subst h
  rintro A X e hA j ⟨hj, hnt⟩
  have h1 : Nontrivial ((generalLinearDerivative T ψ (N + 1) j hj.2).obj X) :=
    (nontrivial_generalLinearDerivative_iff T ψ rfl hj.2 hj.1 X).mpr ⟨hj, hnt⟩
  have h2 : Nontrivial ((generalLinearDerivative T ψ (N + 1) j hj.2).obj A) :=
    (Langlands.Derivative.LevelCalculus.nontrivial_iff_of_iso ((generalLinearDerivative T ψ (N + 1) j hj.2).mapIso e)).mp h1
  by_contra hjc
  exact not_subsingleton _ (hA j hj.2 hj.1 hjc)

/-- Homogeneity of the restricted binary product gives homogeneity of any
isomorphic `GL` representation. -/
theorem isGeneralLinearHomogeneous_of_restrictedProduct {a b M N m n : ℕ}
    (ha : a = m + 1) (hb : b = n + 1) (e : a + b = M) (hM : M = N + 1) :
    letI := T.topology
    ∀ (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier))
      (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear b F.Carrier))
      (X : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear M F.Carrier)),
      (X ≅ (generalLinearRankCast T e).obj ((T.binaryNormalizedProductFunctor a b).obj (A, B))) →
      IsHomogeneous T ψ ((restrictedProduct T m n).obj
        ((generalLinearRankCast T ha).obj A, (generalLinearRankCast T hb).obj B)) →
      IsHomogeneous T ψ ((generalLinearRestriction T N).obj ((generalLinearRankCast T hM).obj X)) := by
  let _ := T.topology
  subst ha hb hM
  obtain rfl : N = m + n + 1 := by omega
  intro A B X i hH
  exact isHomogeneous_of_iso T ψ ((generalLinearRestriction T (m + n + 1)).mapIso i.symm) hH

end Bridges

section Induction

variable (T : F.TopologicalData)

/-- The exclusion in the second case of Zelevinsky's argument for a binary
product: no nonzero object embeds in both the restriction and its quotient. -/
def CaseTwoExclusion (m n : ℕ)
    (A : letI := T.topology;
      SmoothRep.{0,uF,uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (B : letI := T.topology;
      SmoothRep.{0,uF,uV} ℂ (GeneralLinear (n + 1) F.Carrier)) : Prop :=
  letI := T.topology
  ∀ (W : SmoothRep.{0,uF,max uF uV} ℂ (mirabolic (m + n + 1) F.Carrier))
    (f : W ⟶ (restrictedProduct T m n).obj (A, B))
    (g : W ⟶ (restrictionQuotient T m n).obj (A, B)),
    Function.Injective (SmoothRep.hom f) → Function.Injective (SmoothRep.hom g) →
      Nontrivial W → False

variable (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
  (hE : Mirabolic.MinusExactnessStatement.{uF, max uF uV} F T)
  (hD : RightMixedProductPhiMinusDetection.{uF, max uF uV} F T)
  (hS : MirabolicProductMinus.RightPhiShortExact.{uF, max uF uV} F T)
  (hB : MirabolicProductMinus.RightPhiBoundary.{uF, max uF uV} F T)
  (hR : MirabolicProductRestrictionStatement.{uF, max uF uV} F T)
  (hLD : LeftMixedProductDerivative.{uF, max uF uV} F T)
  (hH : letI := T.topology
    ∀ (k r : ℕ) (ρ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear k F.Carrier))
      (τ : SmoothRep.{0, uF, max uF uV} ℂ (mirabolic r F.Carrier)),
      IsHomogeneous T ψ τ → IsHomogeneous T ψ ((T.leftMixedProductFunctor k r).obj (ρ, τ)))
  (h35 : SegmentSocleDerivativeStatement.{uF, uV})
include hE hD hS hB hR hLD hH h35

/-- Ze80 6.2 by induction on the number of segments, with the second case of
6.3 as a hypothesis on every split datum whose tail is homogeneous. -/
theorem homogeneous_of_caseTwo
    (hC2 : letI := T.topology; ∀ {m n c : ℕ} (Δ : Segment.{uV,uF} T)
      (D : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)),
      T.IsSegmentSocle Δ D →
      ∀ (td : SegmentProductDatum.{uV,uF} T c) (ha : Δ.degree = m + 1) (hb : c = n + 1),
      0 < td.length → td.HasSegmentSocles →
      (∀ Γ ∈ List.ofFn td.segments, Γ.base ≠ Δ.last.twist 1) →
      IsHomogeneous T ψ
        ((generalLinearRestriction T n).obj ((generalLinearRankCast T hb).obj td.induced)) →
      CaseTwoExclusion T m n ((generalLinearRankCast T ha).obj D)
        ((generalLinearRankCast T hb).obj td.induced)) :
    ∀ (ℓ M : ℕ) (d : SegmentProductDatum.{uV, uF} T M) (N : ℕ) (hM : M = N + 1),
      d.length = ℓ + 1 → d.HasSegmentSocles →
      (∀ i j : Fin d.length, i < j →
        (d.segments j).base ≠ ((d.segments i).last).twist 1) →
      IsHomogeneous T ψ
        ((generalLinearRestriction T N).obj ((generalLinearRankCast T hM).obj d.induced)) := by
  let _ := T.topology
  intro ℓ
  induction ℓ with
  | zero =>
    intro M d N hM hl hd _
    have h0 : 0 < d.length := by omega
    subst hM
    let e := SegmentProductOrderedAssembly.singletonIso d hl ⟨0, h0⟩
    apply RestrictionBridge.isHomogeneous_of_single_order T ψ hE
      (d.segments ⟨0, h0⟩).rank
    exact single_order_of_iso T ψ _ (d.shape.singleBlock_size hl ⟨0, h0⟩) _ _ e
      (fun k hk hpos hne => (h35 F T ψ _ _ (hd ⟨0, h0⟩)).1 k hk hpos hne)
  | succ ℓ ih =>
    intro M d N hM hl hd hsep
    obtain ⟨m, ha⟩ : ∃ m, d.shape.headRank hl = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (d.shape.headRank_pos hl)).symm⟩
    obtain ⟨n, hb⟩ : ∃ n, d.shape.tailRank hl = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (d.shape.tailRank_pos hl)).symm⟩
    obtain ⟨e⟩ := nonempty_iso_binary d hl
    have hP : IsHomogeneous T ψ
        ((generalLinearRestriction T n).obj ((generalLinearRankCast T hb).obj (tail d hl).induced)) :=
      ih _ (tail d hl) n hb rfl (tail_hasSegmentSocles d hl hd) (tail_endpoint d hl hsep)
    let Δ := d.segments (d.shape.headIndex hl)
    have hrank : Δ.rank ≤ m + 1 := by
      rw [← ha]
      exact Nat.le_mul_of_pos_left _ Δ.length_pos
    have hm : m = (m + 1 - Δ.rank) + (Δ.rank - 1) := by
      have := Δ.rank_pos
      omega
    apply isGeneralLinearHomogeneous_of_restrictedProduct T ψ ha hb _ hM _ _ _ e
    refine RestrictedProductLevel.isHomogeneous_restrictedProduct T ψ hE hD hS hB hR hLD
      m n (m + 1 - Δ.rank) (Δ.rank - 1) hm _ _ ?_
      (hH _ _ _ _ hP) ?_
    · intro j hj
      have := single_order_of_iso T ψ Δ.rank ha _ _ (Iso.refl _)
        (fun k hk hpos hne => (h35 F T ψ _ _ (hd _)).1 k hk hpos hne) j hj
      have := Δ.rank_pos
      omega
    · change CaseTwoExclusion T m n
        ((generalLinearRankCast T ha).obj (d.blocks (d.shape.headIndex hl)))
        ((generalLinearRankCast T hb).obj (tail d hl).induced)
      exact hC2 Δ (d.blocks (d.shape.headIndex hl)) (hd (d.shape.headIndex hl))
        (tail d hl) ha hb (Nat.succ_pos ℓ)
        (tail_hasSegmentSocles d hl hd) (head_endpoint d hl hsep) hP

end Induction

end Langlands.AllFieldBZ.Classification.SegmentSocleProductHomogeneityInduction
