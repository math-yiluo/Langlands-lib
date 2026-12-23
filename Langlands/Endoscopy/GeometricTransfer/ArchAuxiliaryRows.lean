import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliaryDual
import Langlands.Endoscopy.GeometricTransfer.ArchRowCovariance

/-! # Transfer rows for two auxiliary extensions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J K L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {κ : K ≅ K} {ψ : L ≅ L}
  {E : Auxiliary θ φ} {B : Auxiliary κ ψ}
  (N : NormData α θ) (P : NormData α κ)
  (b : N.Pairs E → ℂˣ) (d : P.Pairs B → ℂˣ)

/-- Comparison of the pinned determinant and the two transition factors on a single
pair of rows. The factors are evaluated with their zero extensions. -/
structure RelatedFactors (δ : Regular φ) (ε : Regular ψ) (z : ℂˣ) : Prop where
  det : absF P.det = absF N.det
  factor : ∀ p, P.extend B d ε p = (z : ℂ) * N.extend E b δ p

theorem RelatedFactors.locus {N : NormData α θ} {P : NormData α κ}
    {b : N.Pairs E → ℂˣ} {d : P.Pairs B → ℂˣ}
    {δ : Regular φ} {ε : Regular ψ} {z : ℂˣ} (h : RelatedFactors N P b d δ ε z) :
    N.locus E δ = P.locus B ε := by
  ext p
  rw [← NormData.extend_ne_zero_iff b, ← NormData.extend_ne_zero_iff d, h.factor]
  exact (mul_ne_zero_iff_left z.ne_zero).symm

variable [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [IsAffine K.X.left] [IsAffine L.X.left] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType L.X.hom]
  (D : SourceData α) (M : Neutral D) (S : StableData E) (Y : StableData B)
  (V W Z : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  [ChartedSpace Z (rationalPoints L)] [LieGroup 𝓘(ℝ, Z) ∞ (rationalPoints L)]
  (h : SourceConverges D V) (k : StableConverges S W) (l : StableConverges Y Z)
  (R : ∀ δ : N.rows E, N.Representatives E δ.val)
  (R' : ∀ ε : P.rows B, P.Representatives B ε.val)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)
  (U : ∀ q : Regular ψ, StableRepresentatives ψ q)

/-- The source representatives may be different. Only the first system needs
the rational conjugation law and compatibility of orbital measures. -/
theorem row_auxiliary (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
    (δ : N.rows E) (ε : P.rows B) {z : ℂˣ} (hz : RelatedFactors N P b d δ.val ε.val z)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    (matching P D M Y V Z h l R' U d).row ε f =
      (z : ℂ) * (matching N D M S V W h k R T b).row δ f := by
  have ht : twistDet P = twistDet N := by rw [twistDet, twistDet, hz.det]
  rw [row_raw, row_raw, ht, mul_left_comm (z : ℂ), Finset.mul_sum (a := (z : ℂ))]
  congr 1
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort (s := (R δ).reps)]
  refine (R δ).classes.sum_congr (R' ε).classes hz.locus _ _ ?_
  rintro p q ⟨x, _, hx⟩
  have hΔ := hb δ.val δ.val 1 (self_translate E δ.val) x p.val.val
  rw [hx, map_one, inv_one, Units.val_one, one_mul] at hΔ
  have hr : sourceRoot P q.val = sourceRoot N p.val := by
    unfold sourceRoot
    rw [← hx, moving_conj, hz.det]
  rw [hz.factor, hΔ, hr, full_conj D V p.val q.val x hx (hd.source _ _ x hx)]
  conv_rhs => rw [← one_mul (_ * _), ← Units.mul_inv (D.ω x)]
  ring

variable (A : Glue S Y W Z) (hc : A.Covers) (ha : A.Equivariant)
  (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
  (hr : ∀ ε : P.rows B, ∃ δ : N.rows E, A.Paired δ.val ε.val ∧
    RelatedFactors N P b d δ.val ε.val (A.weight δ.val.val ε.val.val))
  (m : I D M V h →L[ℂ] SI S W k T) (n : I D M V h →L[ℂ] SI Y Z l U)
  (hm : (matching N D M S V W h k R T b).IsTransfer m.toLinearMap)
  (hn : (matching P D M Y V Z h l R' U d).IsTransfer n.toLinearMap)
  (hs : (matching P D M Y V Z h l R' U d).Determines)

include hb hd hr hm hn hs in
theorem transfer_auxiliary (x : I D M V h) :
    A.stableEquiv k l T U hc ha (m x) = n x := by
  refine A.transfer k l T U hc _ _ ?_ hs _ _ hm hn x
  intro ε
  obtain ⟨δ, he, hz⟩ := hr ε
  exact ⟨δ, he, row_auxiliary N P b d D M S Y V W Z h k l R R' T U hb hd δ ε hz⟩

include hb hd hr hm hn hs in
theorem transpose_auxiliary {O : Set (rationalPoints H)} {Q : Set (rationalPoints K)}
    (ho : A.Supports O Q) (δ : stableOver Y Z l U Q) :
    (A.dual k l T U hc ha ho δ).val.comp m = δ.val.comp n := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg δ.val (transfer_auxiliary N P b d D M S Y V W Z h k l R R' T U A hc ha
    hb hd hr m n hm hn hs x)

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
