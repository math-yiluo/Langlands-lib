import Langlands.Endoscopy.CoTempered.FlagGlue

/-! # A single family for the ordered pairs of a finite diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel.StandardIntertwining MeasureTheory Filter _root_.Topology

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {K M : Subgroup G} {b : ℕ+} {k : ℕ} {π : Parameters b k → Representation ℂ M V}
local notation "Λ" => Parameters b k

local instance pairMeasurable (U W : Subgroup G) (g : G) :
    MeasurableSpace (WeylQuotient U W g) := borel _

/-- An occurrence remembers its entire initial set and the point used for
continuation. No choice of meromorphic representative is part of the data. -/
structure InitialPair (K : Subgroup G) (π : Λ → Representation ℂ M V) where
  src : LeviParabolic M
  tgt : LeviParabolic M
  volume : Measure (WeylQuotient src.N tgt.N 1)
  U : Set Λ
  x : Λ
  chamber : U ∈ 𝓝 x
  initial : ∃ T, MeromorphicPair K src tgt π T ∧ ∀ p ∈ U, src.Realizes tgt (π p) volume (T p)

namespace InitialPair
variable {ι : Type*} (E : ι → InitialPair K π) (S : Set (LeviParabolic M))
  (μ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1))

/-- The formula that must be retained for one occurrence of a pair. -/
def Fits (e : InitialPair K π) (J : ∀ p, SameLeviFamily M (π p)) : Prop :=
  ∀ p ∈ e.U, e.src.Realizes e.tgt (π p) e.volume (J p e.src e.tgt)

/-- In each nonempty fiber of the map to pairs it suffices to have a
single initial set meeting all the others on open sets. -/
def Overlaps : Prop :=
  ∀ i, ∃ j, (E j).src = (E i).src ∧ (E j).tgt = (E i).tgt ∧
    ∀ l, (E l).src = (E i).src → (E l).tgt = (E i).tgt →
      (interior ((E j).U ∩ (E l).U)).Nonempty

/-- Independent continuation data on the pairs not occurring as arrows. -/
def Remaining : Prop :=
  ∀ P ∈ S, ∀ Q ∈ S, (¬ ∃ i, (E i).src = P ∧ (E i).tgt = Q) →
    ∃ T, MeromorphicPair K P Q π T ∧ ∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, P.Realizes Q (π p) (μ P Q) (T p)

variable [Finite ι] (closed : IsClosed (M : Set G)) (smooth : ∀ p, IsSmooth (π p))
  (flat : ∀ i, (E i).src.HasFlatExtensions K π)
  (iw : ∀ i, ∀ g : G, ∃ a ∈ (E i).tgt.P, ∃ t ∈ K, g = a * t)
  (meas : ∀ i, (E i).volume = μ (E i).src (E i).tgt)
  (overlap : Overlaps E)

include closed smooth flat iw meas overlap in
private theorem fiber (P Q : LeviParabolic M) (i : ι) (hi : (E i).src = P) (hi' : (E i).tgt = Q) :
    ∃ T, MeromorphicPair K P Q π T ∧ ∀ j, (E j).src = P → (E j).tgt = Q →
      ∀ p ∈ (E j).U, P.Realizes Q (π p) (μ P Q) (T p) := by
  classical
  let F := {j : ι // (E j).src = P ∧ (E j).tgt = Q}
  have hf (j : F) : ∃ T, MeromorphicPair K P Q π T ∧
      ∀ p ∈ (E j.val).U, P.Realizes Q (π p) (μ P Q) (T p) := by
    have h := (E j.val).initial
    rw [meas j.val,j.property.1,j.property.2] at h
    exact h
  choose T hT hr using hf
  obtain ⟨j,hj,hj',ho⟩ := overlap i
  let j₀ : F := ⟨j,hj.trans hi,hj'.trans hi'⟩
  have hP : P.HasFlatExtensions K π := hi ▸ flat i
  have hQ : ∀ g : G, ∃ a ∈ Q.P, ∃ t ∈ K, g = a * t := hi' ▸ iw i
  obtain ⟨J,hJ,hrJ⟩ := MeromorphicPair.glue (Set.finite_univ (α := F))
    (Set.mem_univ j₀) closed smooth hP hQ (fun l => (E l.val).U)
    (fun l _ => ho _ (l.property.1.trans hi.symm) (l.property.2.trans hi'.symm))
    T (fun l _ => hT l) (fun l _ => hr l)
  exact ⟨J,hJ,fun l h h' => hrJ ⟨l,h,h'⟩ (Set.mem_univ _)⟩

include closed smooth flat iw meas overlap in
/-- Assemble on an ambient set of parabolics. Every given initial formula
survives, including the values on the exceptional sets of continuation. -/
theorem assemble (rest : Remaining E S μ) :
    ∃ J : ∀ p, SameLeviFamily M (π p), SameLeviFamily.MeromorphicOn K S π J ∧
      SameLeviFamily.RealizesOn S π μ J ∧ ∀ i, (E i).Fits J := by
  classical
  have one (P Q : LeviParabolic M) :
      ∃ T : ∀ p, (P.toParabolic.ind (π p)).IntertwiningMap (Q.toParabolic.ind (π p)),
        (P ∈ S → Q ∈ S → MeromorphicPair K P Q π T ∧
          ∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, P.Realizes Q (π p) (μ P Q) (T p)) ∧
        ∀ i, (E i).src = P → (E i).tgt = Q →
          ∀ p ∈ (E i).U, P.Realizes Q (π p) (μ P Q) (T p) := by
    by_cases h : ∃ i, (E i).src = P ∧ (E i).tgt = Q
    · obtain ⟨i,hi,hi'⟩ := h
      obtain ⟨T,hT,hU⟩ := fiber E μ closed smooth flat iw meas overlap P Q i hi hi'
      exact ⟨T,fun _ _ => ⟨hT,interior (E i).U,isOpen_interior,
        ⟨_,mem_interior_iff_mem_nhds.mpr (E i).chamber⟩,
        fun p hp => hU i hi hi' p (interior_subset hp)⟩,hU⟩
    · by_cases hs : P ∈ S ∧ Q ∈ S
      · obtain ⟨T,ht⟩ := rest P hs.1 Q hs.2 h
        exact ⟨T,fun _ _ => ht,fun i hi hi' => (h ⟨i,hi,hi'⟩).elim⟩
      · exact ⟨fun _ => 0,fun hP hQ => (hs ⟨hP,hQ⟩).elim,fun i hi hi' => (h ⟨i,hi,hi'⟩).elim⟩
  choose T hT hU using one
  refine ⟨fun p P Q => T P Q p,fun P hp Q hq => (hT P Q hp hq).1,
    fun P hp Q hq => (hT P Q hp hq).2,?_⟩
  intro i p hp
  rw [meas i]
  exact hU _ _ i rfl rfl p hp

end InitialPair
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
