import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts
import Langlands.AllFieldBZ.Representation.Induction.SingleBlock
import Langlands.Representation.Classification.SegmentSocleProductData
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Category.UniverseLift
import Langlands.Group.GL.RankReindex

/-! A singleton segment induction realizes its supercuspidal block. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AllFieldBZ.Classification.SegmentSingleton

open Langlands.Classification
open LocalFieldPackage.TopologicalData

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- The segment consisting of one cuspidal class. -/
def singleton (ρ : CuspidalDatum.{uV,uF} T) : Segment.{uV,uF} T :=
  ⟨ρ, 1, Nat.one_pos⟩

/-- The degree of the singleton is the cuspidal rank. -/
theorem singleton_degree (ρ : CuspidalDatum.{uV,uF} T) :
    (singleton T ρ).degree = ρ.rank :=
  Nat.one_mul _

/-- Transport an actual smooth representation along equality of ranks. -/
def castRank {r s : ℕ} (h : r = s)
    (A : letI := T.topology; SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier)) :
    letI := T.topology
    SmoothRep.{0,uF,uV} ℂ (GeneralLinear s F.Carrier) :=
  h ▸ A

private def castRankEquiv {r s : ℕ} (h : r = s)
    (A : letI := T.topology; SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier)) :
    letI := T.topology
    Representation.Equiv (A.representation.comp
      (GeneralLinear.reindex (R := F.Carrier) (finCongr h)).symm.toMonoidHom)
      (castRank T h A).representation := by
  let := T.topology
  subst s
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ A) ?_
  intro g
  rw [GeneralLinear.reindex_finCongr_rfl, MulEquiv.refl_symm]
  rfl

private theorem singleCuspidalProductEquiv {k n : ℕ}
    (ρ : Fin k → CuspidalDatum.{uV,uF} T) (h : ∑ i, (ρ i).rank = n)
    (A : letI := T.topology
      ∀ i, GeneralLinear.SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := (ρ i).rank))
    (hk : k = 1) (i : Fin k) :
    letI := T.topology
    let B := T.cuspidalShape ρ h
    Nonempty ((T.cuspidalProductInduced ρ h A).representation.Equiv
      ((A i).obj.representation.comp (GeneralLinear.reindex (R := F.Carrier)
        (finCongr (B.singleBlock_size hk i))).symm.toMonoidHom)) := by
  let := T.topology
  intro B
  exact ⟨T.singleBlockNormalizedProductEquiv B hk
    (fun j => (A j).obj.representation) (fun j => (A j).obj.isSmooth) i⟩

private theorem singletonInducedEquiv (ρ : CuspidalDatum.{uV,uF} T)
    (A : letI := T.topology
      GeneralLinear.SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := ρ.rank)) :
    letI := T.topology
    Nonempty ((T.segmentInduced (singleton T ρ) A).representation.Equiv
      (castRank T (singleton_degree T ρ).symm A.obj).representation) := by
  let := T.topology
  let Δ := singleton T ρ
  let ρ' : Fin 1 → CuspidalDatum.{uV,uF} T := fun i => Δ.member i
  let h : ∑ i, (ρ' i).rank = Δ.degree := by
    simp [ρ', Δ, Segment.member, Segment.degree, singleton]
  let i : Fin 1 := 0
  let τ : ∀ i : Fin 1, GeneralLinear.SupercuspidalRep.{uF,uV}
      (F := F.Carrier) (n := (ρ' i).rank) := T.segmentFactor Δ A
  have hi : (i : ℕ) = 0 := rfl
  obtain ⟨e⟩ := singleCuspidalProductEquiv T ρ' h τ rfl i
  have hτ : (τ i).obj.representation = A.obj.representation := by
    change twist (T.determinantPowerCharacter ρ.rank ((i : ℕ) : ℝ)) A.obj.representation =
      A.obj.representation
    rw [hi, Nat.cast_zero, show T.determinantPowerCharacter ρ.rank 0 = 1 from realPowerCharacter_zero _,
      twist_one]
  let e₁ := equivOfRepresentationEq hτ
  let m := (GeneralLinear.reindex (R := F.Carrier)
    (finCongr (singleton_degree T ρ).symm)).symm.toMonoidHom
  let e₂ : Representation.Equiv ((τ i).obj.representation.comp m)
      (A.obj.representation.comp m) :=
    Representation.Equiv.mk e₁.toLinearEquiv (fun g => e₁.isIntertwining' (m g))
  let e₃ := castRankEquiv T (singleton_degree T ρ).symm A.obj
  have hProduct : T.segmentInduced (singleton T ρ) A = T.cuspidalProductInduced ρ' h τ := rfl
  rw [hProduct]
  exact ⟨e.trans (e₂.trans e₃)⟩

private theorem isIrreducible_castRank {r s : ℕ} (h : r = s) :
    letI := T.topology
    ∀ B : SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier),
      B.IsIrreducible → (castRank T h B).IsIrreducible := by
  subst s
  intro B hB
  exact hB

/-- The singleton induction has the supercuspidal block as its strong socle. -/
theorem singleton_isSegmentSocle (ρ : CuspidalDatum.{max uF uV,uF} T)
    (A : letI := T.topology
      GeneralLinear.SupercuspidalRep.{uF,max uF uV} (F := F.Carrier) (n := ρ.rank))
    (hA : ρ.IsRepresentedBy A) :
    T.IsSegmentSocle (singleton T ρ) (castRank T (singleton_degree T ρ).symm A.obj) := by
  let := T.topology
  obtain ⟨e⟩ := singletonInducedEquiv T ρ A
  have hB := isIrreducible_castRank T (singleton_degree T ρ).symm A.obj A.property.1
  refine ⟨A, hA, ?_⟩
  exact IsIrreducibleSubrepresentation.isIrreducibleSocle_of_irreducible
    ⟨hB, e.symm.toIntertwiningMap, e.symm.injective⟩
    ((Weil.IsomorphismInvariance.irreducible_iff e).mpr hB)

private theorem isSupercuspidal_castRank {r s : ℕ} (h : r = s) :
    letI := T.topology
    ∀ A : SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier),
      GeneralLinear.IsSupercuspidal A.representation →
        GeneralLinear.IsSupercuspidal (castRank T h A).representation := by
  subst s
  intro A hA
  exact hA

/-- Every actual socle of a singleton segment is supercuspidal. -/
theorem isSupercuspidal_of_isSegmentSocle_length_one
    (Δ : Segment.{uV,uF} T) (hΔ : Δ.length = 1) :
    letI := T.topology
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier),
      T.IsSegmentSocle Δ π → GeneralLinear.IsSupercuspidal π.representation := by
  let := T.topology
  obtain ⟨ρ, m, hm⟩ := Δ
  change m = 1 at hΔ
  subst m
  intro π ⟨A, _, hπ, j, hj, _⟩
  let X := castRank T (singleton_degree T ρ).symm A.obj
  let P := SmoothRep.universeLift.{uF} X
  let eX := SmoothRep.universeLiftEquiv.{uF} X
  obtain ⟨e⟩ := singletonInducedEquiv.{uF,uV} T ρ A
  have hP : P.IsIrreducible := (SmoothRep.isIrreducible_universeLift_iff X).mpr
    (isIrreducible_castRank T (singleton_degree T ρ).symm A.obj A.property.1)
  have hs : IsIrreducibleSubrepresentation P.representation π.representation :=
    IsIrreducibleSubrepresentation.of_equiv (e.trans eX) ⟨hπ, j, hj⟩
  have hs' := hs.isIrreducibleSocle_of_irreducible hP
  obtain ⟨e'⟩ := hs'.nonempty_equiv_of_subrepresentation hP
    (Representation.IntertwiningMap.id P.representation) Function.injective_id
  exact GeneralLinear.isSupercuspidal_of_equiv (eX.trans e')
    (isSupercuspidal_castRank T (singleton_degree T ρ).symm A.obj A.property.2)

end Langlands.AllFieldBZ.Classification.SegmentSingleton
