import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleDerivativeStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductRankZero
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductCuspidalEmbedding
import Langlands.AllFieldBZ.Representation.Classification.NonjuxtaposedSegmentSupport
import Langlands.Representation.Classification.TrivialGroupQuotient
import Langlands.Representation.Filtration.SubquotientAlgebraProof

/-! Support witnesses for actual constituents of derivatives of segment products. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification.SegmentSocleDerivativeConstituentSupport

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open SegmentProductCuspidalEmbedding NonjuxtaposedSegmentSupport
open Langlands.Classification (isIrreducibleQuotient_of_subsingleton_linearEquiv)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- An irreducible subquotient of a representation embedded in a supplied
cuspidal product has that product's multiset as a support. -/
theorem support_of_embedding {n : ℕ}
    {A D : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {s : Multiset (CuspidalDatum.{uV, uF} T)}
    (hA : EmbedsCuspidal T A s)
    (hD : letI := T.topology; D.IsIrreducible)
    (hDA : letI := T.topology; SmoothRep.IsSubquotient D A) :
    T.IsSupercuspidalSupport D s := by
  let := T.topology
  obtain ⟨r, ρ, hρ, R, hR, hρs, f, hf⟩ := hA
  refine ⟨r, ρ, hρs, hρ, R, hR, hD, ?_⟩
  exact smoothSubquotientTransitivity ℂ _ _ _ _ hDA
    (SmoothRep.IsSubrepresentation.isSubquotient ⟨f, hf⟩)

/-- Every irreducible constituent of a supplied segment-socle product has
exactly the multiset of all segment members as a support. -/
theorem support_of_product {n : ℕ} (d : SegmentProductDatum.{uV, uF} T n)
    (hd : d.HasSegmentSocles)
    (D : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hD : letI := T.topology; D.IsIrreducible)
    (hDA : letI := T.topology; SmoothRep.IsSubquotient D d.induced) :
    T.IsSupercuspidalSupport D d.multisegment.cuspidalContent :=
  support_of_embedding T (embedsCuspidal_induced d hd) hD hDA

/-- A supplied segment socle embeds in the product of its ordered members. -/
theorem segment_embedding (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hA : T.IsSegmentSocle Δ A) : EmbedsCuspidal T A Δ.cuspidalContent := by
  let := T.topology
  obtain ⟨R, hR, h⟩ := hA
  refine ⟨Δ.length, (fun i => Δ.member i), by simp [Segment.member, Nat.mul_comm],
    T.segmentFactor Δ R, T.segmentFactor_isRepresentedBy Δ hR, rfl, ?_⟩
  exact ⟨SmoothRep.ofHom h.2.choose, h.2.choose_spec.1⟩

/-- At rank zero, every irreducible representation is a constituent of the
empty cuspidal product, so its support is the empty multiset. -/
theorem support_zero
    (D : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear 0 F.Carrier))
    (hD : letI := T.topology; D.IsIrreducible) :
    T.IsSupercuspidalSupport D (0 : Multiset (CuspidalDatum.{uV, uF} T)) := by
  let := T.topology
  let ρ : Fin 0 → CuspidalDatum.{uV, uF} T := Fin.elim0
  have hρ : ∑ i, (ρ i).rank = 0 := by simp
  let R : ∀ i, SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := (ρ i).rank) :=
    fun i => i.elim0
  let P := T.cuspidalProductInduced ρ hρ R
  let : Subsingleton (GeneralLinear 0 F.Carrier) := subsingleton_of_rank_eq_zero rfl
  let eP : P ≃ₗ[ℂ] ℂ := SegmentProductRankZero.zeroProductLineEquiv (T.cuspidalShape ρ hρ)
    (fun i => (R i).obj)
  obtain ⟨_, q, hq⟩ := isIrreducibleQuotient_of_subsingleton_linearEquiv
    P.representation D.representation hD eP
  exact ⟨0, ρ, by simp [ρ], hρ, R, (fun i => i.elim0), hD,
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q, hq⟩⟩

/-- An irreducible constituent forces its source to be nonzero. -/
theorem nontrivial_of_constituent {n : ℕ}
    {A D : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hD : letI := T.topology; D.IsIrreducible)
    (hDA : letI := T.topology; SmoothRep.IsSubquotient D A) : Nontrivial A := by
  let := T.topology
  apply not_subsingleton_iff_nontrivial.mp
  intro hA
  obtain ⟨X, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp hDA
  have hDz : Subsingleton D := ⟨fun d e => by
    obtain ⟨x, rfl⟩ := hq d
    obtain ⟨y, rfl⟩ := hq e
    exact congrArg (SmoothRep.hom q) (hi (hA.elim _ _))⟩
  let : D.representation.IsIrreducible := hD
  exact (not_nontrivial_iff_subsingleton.mpr hDz)
    (IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F.Carrier))
      D.representation.asModule)

/-- Equality transport of ranks preserves a supplied support witness. -/
theorem support_rankCast_iff {a b : ℕ} (h : a = b)
    (D : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier))
    (s : Multiset (CuspidalDatum.{uV, uF} T)) :
    T.IsSupercuspidalSupport ((generalLinearRankCast T h).obj D) s ↔
      T.IsSupercuspidalSupport D s := by
  subst h
  rfl

/-- Equality transport of ranks preserves irreducibility. -/
theorem irreducible_rankCast {a b : ℕ} (h : a = b)
    (D : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier))
    (hD : letI := T.topology; D.IsIrreducible) :
    letI := T.topology; ((generalLinearRankCast T h).obj D).IsIrreducible := by
  subst h
  exact hD

/-- Equality transport of ranks preserves actual subquotient occurrences. -/
theorem subquotient_rankCast {a b : ℕ} (h : a = b)
    {D A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    (hDA : letI := T.topology; SmoothRep.IsSubquotient D A) :
    letI := T.topology
    SmoothRep.IsSubquotient ((generalLinearRankCast T h).obj D)
      ((generalLinearRankCast T h).obj A) := by
  subst h
  exact hDA

/-- A simple constituent of a segment derivative chooses either the unchanged
segment or its end truncation, with the corresponding derivative order. -/
theorem segment_support
    (hSegment : SegmentSocleDerivativeStatement.{uF,uV})
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hA : T.IsSegmentSocle Δ A) (i : ℕ) (hi : i ≤ Δ.degree)
    (D : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (Δ.degree - i) F.Carrier))
    (hD : letI := T.topology; D.IsIrreducible)
    (hDA : letI := T.topology
      SmoothRep.IsSubquotient D ((generalLinearDerivative T ψ Δ.degree i hi).obj A)) :
    ∃ b : Bool, i = (if b then Δ.rank else 0) ∧
      T.IsSupercuspidalSupport D (residualContent Δ b) := by
  let := T.topology
  by_cases hi0 : i = 0
  · subst i
    exact ⟨false, rfl, support_of_embedding T (segment_embedding T Δ A hA) hD hDA⟩
  have hseg := hSegment F T ψ Δ A hA
  have hir : i = Δ.rank := by
    by_contra hne
    exact (not_nontrivial_iff_subsingleton.mpr (hseg.1 i hi (by omega) hne))
      (nontrivial_of_constituent T hD hDA)
  subst i
  refine ⟨true, rfl, ?_⟩
  by_cases h₂ : 2 ≤ Δ.length
  · let Δ' : Segment.{uV, uF} T := ⟨Δ.base, Δ.length - 1, by omega⟩
    have hdeg : Δ.degree - Δ.rank = Δ'.degree := by
      simpa only [Segment.degree, Δ', Nat.one_mul] using
        (Nat.sub_mul Δ.length 1 Δ.rank).symm
    let A' := (generalLinearRankCast T hdeg).obj
      ((generalLinearDerivative T ψ Δ.degree Δ.rank hi).obj A)
    have hA' : T.IsSegmentSocle Δ' A' := hseg.2.2 hi h₂ hdeg
    have hD' := irreducible_rankCast T hdeg D hD
    have hDA' := subquotient_rankCast T hdeg hDA
    have hs := support_of_embedding T (segment_embedding T Δ' A' hA') hD' hDA'
    have hs' := (support_rankCast_iff T hdeg D Δ'.cuspidalContent).mp hs
    rw [residualContent_true_of_two_le Δ h₂]
    exact hs'
  · have h₁ : Δ.length = 1 := by have := Δ.length_pos; omega
    have hdeg : Δ.degree - Δ.rank = 0 := by
      simp only [Segment.degree, h₁, Nat.one_mul, Nat.sub_self]
    have hs := support_zero T ((generalLinearRankCast T hdeg).obj D)
      (irreducible_rankCast T hdeg D hD)
    have hs' := (support_rankCast_iff T hdeg D 0).mp hs
    rw [residualContent_true_of_length_one Δ h₁]
    exact hs'

end Langlands.AllFieldBZ.Classification.SegmentSocleDerivativeConstituentSupport
