import Langlands.Endoscopy.CoTempered.FlagUnique
import Langlands.Endoscopy.CoTempered.FlagDiagonal
import Langlands.Topology.CompactNormCharacter

/-! # Unions of initial domains for repeated unramified integrals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Plancherel.StandardIntertwining MeasureTheory Filter _root_.Topology

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {K M : Subgroup G} {b : ℕ+} {k : ℕ} {π : Parameters b k → Representation ℂ M V}
local notation "Λ" => Parameters b k
attribute [local instance] pairMeasurable

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- Continuous Levi projection sends the compact intersection to a subgroup
on which all the defining positive characters are trivial. -/
theorem Valuations.projected_one (D : Valuations M b k) (P : LeviParabolic M)
    (hK : IsCompact (K : Set G)) (closed : IsClosed (P.P : Set G))
    (proj : Continuous P.split.projection) (a : P.P) (ha : (a : G) ∈ K) :
    D.H (P.split.projection a) = 1 := by
  apply D.trivial
  apply (mem_commonNormKernel _ _).mpr
  intro i
  exact Langlands.RankinSelberg.LastRowReduction.eq_one_of_isCompact
    ((D.ν i).comp P.split.projection) ((D.continuous i).comp proj) (K.comap P.P.subtype)
    (closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK) (j := a) ha

namespace InitialPair
variable {ι : Type*} (E : ι → InitialPair K π)
  (S : Set (LeviParabolic M)) (μ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1))

/-- Union over all occurrences of the ordered pair, including points at
which clearing denominators gives no information. -/
def region (P Q : LeviParabolic M) : Set Λ :=
  {p | ∃ i, (E i).src = P ∧ (E i).tgt = Q ∧ p ∈ (E i).U}

variable [Finite ι] (D : Valuations M b k) (ρ : Representation ℂ M V)
  (eπ : π = unramifiedTwist ρ D.H D.q) (smooth : IsSmooth ρ)
  (closed : IsClosed (M : Set G)) (ho : IsOpen (K : Set G)) (hK : IsCompact (K : Set G))
  (geom : ∀ i, IsClosed ((E i).src.P : Set G) ∧ Continuous (E i).src.split.projection)
  (src : ∀ i, ∀ g : G, ∃ a ∈ (E i).src.P, ∃ t ∈ K, g = a * t)
  (tgt : ∀ i, ∀ g : G, ∃ a ∈ (E i).tgt.P, ∃ t ∈ K, g = a * t)
  (meas : ∀ i, (E i).volume = μ (E i).src (E i).tgt)

include eπ smooth closed ho hK geom src tgt meas

private theorem joint (i : ι) :
    ∃ T, MeromorphicPair K (E i).src (E i).tgt π T ∧
      ∀ p ∈ region E (E i).src (E i).tgt,
        (E i).src.Realizes (E i).tgt (π p) (E i).volume (T p) := by
  classical
  rw [meas i]
  let P := (E i).src
  let Q := (E i).tgt
  let : BorelSpace (WeylQuotient P.N Q.N 1) := ⟨rfl⟩
  let F := {j : ι // (E j).src = P ∧ (E j).tgt = Q}
  let j₀ : F := ⟨i,rfl,rfl⟩
  let U (j : F) := (E j.val).U
  have hf (j : F) : ∃ T, MeromorphicPair K P Q π T ∧
      ∀ p ∈ U j, P.Realizes Q (π p) (μ P Q) (T p) := by
    have h := (E j.val).initial
    rw [meas j.val,j.property.1,j.property.2] at h
    exact h
  choose T hT hr using hf
  have ne (j : F) : (interior (U j)).Nonempty :=
    ⟨_,mem_interior_iff_mem_nhds.mpr (E j.val).chamber⟩
  have hall : OffZeros (fun p => ∀ j ∈ (Set.univ : Set F), T j₀ p = T j p) := by
    refine OffZeros.forall_mem Set.finite_univ ?_
    intro j _
    exact MeromorphicPair.agree_twists (μ := μ P Q) D ρ eπ smooth closed ho (src i) (tgt i)
      (D.projected_one P hK (geom i).1 (geom i).2) (hT j₀) (hT j)
      isOpen_interior (ne j₀) isOpen_interior (ne j)
      (fun p hp => hr j₀ p (interior_subset hp)) (fun p hp => hr j p (interior_subset hp))
  refine ⟨MeromorphicPair.patch Set.univ j₀ U T,(hT j₀).congr_offZeros (hall.imp ?_),?_⟩
  · intro p hp
    unfold MeromorphicPair.patch
    split
    · exact hp _ (Set.mem_univ _)
    · rfl
  · rintro p ⟨j,hj,hj',hp⟩
    have h : ∃ l ∈ (Set.univ : Set F), p ∈ U l := ⟨⟨j,hj,hj'⟩,Set.mem_univ _,hp⟩
    unfold MeromorphicPair.patch
    rw [dite_eq_left h]
    exact hr _ p h.choose_spec.2

/-- Each initial domain is retained in full, even when different
occurrences of an ordered pair have disjoint initial domains. -/
theorem assembleTwists (sm : ∀ p, IsSmooth (π p))
    (flat : ∀ i, (E i).src.HasFlatExtensions K π)
    (mem : ∀ i, (E i).src ∈ S)
    (diag : ∀ P ∈ S, ∃ T, MeromorphicPair K P P π T ∧
      ∀ z, P.Realizes P (π z) (μ P P) (T z))
    (rest : RemainingAway E S μ) :
    ∃ J : ∀ p, SameLeviFamily M (π p), SameLeviFamily.MeromorphicOn K S π J ∧
      SameLeviFamily.RealizesOn S π μ J ∧ ∀ i, (E i).Fits J := by
  have sub (i : ι) : (E i).U ⊆ region E (E i).src (E i).tgt :=
    fun _ hp => ⟨i,rfl,rfl,hp⟩
  let F (i : ι) : InitialPair K π := { E i with
    U := region E (E i).src (E i).tgt
    chamber := Filter.mem_of_superset (E i).chamber (sub i)
    initial := joint E μ D ρ eπ smooth closed ho hK geom src tgt meas i }
  have ov : OverlapsAway F := by
    intro i _
    refine ⟨i,rfl,rfl,?_⟩
    intro j hj hj'
    have h : (F i).U ∈ 𝓝 (E j).x :=
      Filter.mem_of_superset (E j).chamber (fun _ hp => ⟨j,hj,hj',hp⟩)
    exact ⟨_,mem_interior_iff_mem_nhds.mpr (inter_mem h (F j).chamber)⟩
  obtain ⟨J,hJ,hr,hf⟩ := assembleAway F S μ closed sm flat tgt mem meas diag ov rest
  exact ⟨J,hJ,hr,fun i p hp => hf i p (sub i hp)⟩

end InitialPair
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
