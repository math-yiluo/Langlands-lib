import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductEmbeddingStatement
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalEmbeddingProof
import Langlands.AllFieldBZ.Representation.Classification.SingletonSegmentSocle
import Langlands.Representation.Classification.SegmentSocleProductData
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductRankZero

/-! Realizing every supercuspidal embedding as a segment-socle product embedding. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData
open Langlands.Classification
open SegmentSingleton (singleton singleton_degree castRank singleton_isSegmentSocle)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private def ofCuspidals {k n : ℕ} (ρ : Fin k → CuspidalDatum.{max uF uV,uF} T)
    (h : ∑ i, (ρ i).rank = n)
    (A : letI := T.topology
      ∀ i, GeneralLinear.SupercuspidalRep.{uF,max uF uV}
        (F := F.Carrier) (n := (ρ i).rank)) : SegmentProductDatum.{max uF uV,uF} T n where
  length := k
  segments i := singleton T (ρ i)
  degree_sum := by simpa only [singleton_degree] using h
  blocks i := castRank T (singleton_degree T (ρ i)).symm (A i).obj

private def normalizedProductRankCastIso {k n : ℕ} (r s : Fin k → ℕ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hrs : ∀ i, r i = s i) (hrsum : ∑ i, r i = n) (hssum : ∑ i, s i = n)
    (A : letI := T.topology
      ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (r i) F.Carrier)) :
    letI := T.topology
    (T.normalizedProductInductionFunctor ⟨k, s, hs, hssum⟩).obj
      (fun i => castRank T (hrs i) (A i)) ≅
    (T.normalizedProductInductionFunctor ⟨k, r, hr, hrsum⟩).obj A := by
  cases funext hrs
  exact Iso.refl _

private theorem hasSocleEmbedding_of_cuspidals {k n : ℕ}
    {ρ : Fin k → CuspidalDatum.{max uF uV,uF} T}
    {π : letI := T.topology;
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hπ : T.IsCuspidalSubrepresentation ρ π) :
    ∃ d : SegmentProductDatum.{max uF uV,uF} T n, d.HasSocleEmbedding π := by
  let := T.topology
  obtain ⟨h, A, hA, hsub⟩ := hπ
  let d := ofCuspidals T ρ h A
  let e : d.induced ≅ T.cuspidalProductInduced ρ h A :=
    normalizedProductRankCastIso T (fun i => (ρ i).rank) (fun i => (d.segments i).degree)
      (fun i => (ρ i).rank_pos) (fun i => (d.segments i).degree_pos)
      (fun i => (singleton_degree T (ρ i)).symm) h d.degree_sum (fun i => (A i).obj)
  exact ⟨d, fun i => singleton_isSegmentSocle T (ρ i) (A i) (hA i),
    hsub.of_equiv (SmoothRep.equivOfIso e.symm)⟩

private theorem hasSocleEmbedding_rankZero
    (π : letI := T.topology;
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear 0 F.Carrier))
    (hπ : letI := T.topology; π.IsIrreducible) :
    ∃ d : SegmentProductDatum.{max uF uV,uF} T 0, d.HasSocleEmbedding π := by
  let := T.topology
  let d : SegmentProductDatum.{max uF uV,uF} T 0 :=
    ⟨0, Fin.elim0, by simp, fun i => i.elim0⟩
  have : Subsingleton (GeneralLinear 0 F.Carrier) :=
    GeneralLinear.subsingleton_of_rank_eq_zero rfl
  obtain ⟨_, j, hj, _⟩ :=
    isIrreducibleSocle_of_subsingleton_linearEquiv d.induced.representation π.representation hπ
      (SegmentProductRankZero.zeroDatumLineEquiv d)
  exact ⟨d, fun i => i.elim0, hπ, j, hj⟩

/-- Every irreducible smooth module embeds in a normalized product of actual
segment socles. -/
theorem segmentSocleProductEmbedding : SegmentSocleProductEmbeddingStatement.{uF,uV} := by
  intro F T
  let := T.topology
  intro n π hπ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hasSocleEmbedding_rankZero.{uF,uV} T π hπ
  · obtain ⟨_, ρ, hρ⟩ := glSupercuspidalEmbedding.{max uF uV,uF} F T n hn π hπ
    exact hasSocleEmbedding_of_cuspidals.{uF,uV} T hρ

end Langlands.AllFieldBZ.Classification
