import Langlands.Endoscopy.GenericIntertwining.AdjacentFrame
import Langlands.Endoscopy.GenericIntertwining.ReflectedBlockPairs

/-! # Opposite weights on a separating Levi and reflection of frame normalizers -/

noncomputable section
open scoped Classical ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ClassicalWeight Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.Endoscopy.LocalFactor

universe u v

namespace ArthurNormalization

variable {k : Kind} {n : ℕ} {B : Type*} [Field B] {G : Type*} [Group G]
    {A : Frame k n B G} {L : Levi k n} {H J : Subgroup G} {β : Weight n}

/-- Each nonzero restricted coroot occurs in the nilradical with exactly one sign. -/
def OrientedWeights (A : Frame k n B G) (L : Levi k n) (H : Subgroup G) : Prop :=
  ∀ β ∈ restrictedCoroots L, β ≠ 0 →
    (β ∉ nilradicalWeights A L H ↔ -β ∈ nilradicalWeights A L H)

theorem SignedChamber.orientedWeights (h : SignedChamber A L H) (ha : A.Faithful) :
    OrientedWeights A L H :=
  fun _ hr hn => h.complement ha hn (Finset.mem_image.mp hr)

theorem restricted_of_mem_nilradicalWeights (h : β ∈ nilradicalWeights A L H) :
    β ∈ restrictedCoroots L ∧ β ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hr, y, hy, _, hp⟩ := Finset.mem_filter.mp hr
  exact ⟨Finset.mem_image_of_mem _ hr,
    fun he => hp.ne' ((restrict_eval r y hy).symm.trans (congrFun he y))⟩

/-- A regular central cocharacter orients the weights if every coroot positive
on the subgroup pairs strictly positively with it. -/
theorem OrientedWeights.of_cocharacter {y : ClassicalTits.Lattice n}
    (hy : y ∈ L.splitCenter) (ha : NonnegativeOn A H y)
    (hreg : ∀ r ∈ coroots k n, dotProduct r y = 0 → restrict L r = 0)
    (hpos : ∀ r ∈ coroots k n, PositiveOn A L H r → 0 < dotProduct r y) :
    OrientedWeights A L H := by
  have pos {γ : Weight n} (hg : γ ∈ nilradicalWeights A L H) : 0 < γ y := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hr
    rw [restrict_eval r y hy]
    exact hpos r hr hp
  intro β hb hn
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    have hneg : -r ∈ coroots k n := by
      rcases Finset.mem_union.mp hr with hp | hp
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      rw [neg_neg]
      exact Finset.mem_union_left _ hs
    have hlt : dotProduct r y < 0 := by
      apply lt_of_le_of_ne _ (fun e => hn (hreg r hr e))
      exact le_of_not_gt fun e => h (Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨hr, y, hy, ha, e⟩, rfl⟩)
    exact Finset.mem_image.mpr ⟨-r, Finset.mem_filter.mpr
      ⟨hneg, y, hy, ha, by rw [neg_dotProduct]; exact neg_pos.mpr hlt⟩, map_neg _ _⟩
  · intro hneg hp
    exact (neg_neg_of_pos (pos hp)).not_ge (pos hneg).le

/-- Negation exchanges the two sets of weights lost on passage between chambers. -/
theorem OrientedWeights.exchange (h : OrientedWeights A L H) (j : OrientedWeights A L J)
    (β : Weight n) :
    β ∈ nilradicalWeights A L H \ nilradicalWeights A L J ↔
      -β ∈ nilradicalWeights A L J \ nilradicalWeights A L H := by
  have fwd {H J : Subgroup G} (h : OrientedWeights A L H) (j : OrientedWeights A L J)
      {γ : Weight n} (hγ : γ ∈ nilradicalWeights A L H \ nilradicalWeights A L J) :
      -γ ∈ nilradicalWeights A L J \ nilradicalWeights A L H := by
    obtain ⟨hg, hj⟩ := Finset.mem_sdiff.mp hγ
    obtain ⟨hr, hn⟩ := restricted_of_mem_nilradicalWeights hg
    exact Finset.mem_sdiff.mpr ⟨(j γ hr hn).mp hj, fun e => (h γ hr hn).mpr e hg⟩
  exact ⟨fwd h j, fun e => by simpa only [neg_neg] using fwd j h e⟩

variable [TopologicalSpace G] {η : Type*} {std : η → Parabolic G} {M : Subgroup G}
    {P Q : LeviParabolic M} {T : Subgroup G}

/-- When there is only one separating Levi, its weights exhaust the difference. -/
theorem WeightPartition.singleton (h : WeightPartition std M A L)
    (hp : P ∈ parabolicsWithLevi std M) (hq : Q ∈ parabolicsWithLevi std M)
    (ht : separatingLevis std M P Q = {T}) :
    leviWeights A L T (P.P ⊓ T) = nilradicalWeights A L P.P \ nilradicalWeights A L Q.P := by
  ext β
  rw [h.mem_iff hp hq (by rw [ht]; exact Set.finite_singleton T), ht]
  simp

/-- The wall comparison used in `ReflectedBlockPairs.adjacentLineTests`. -/
theorem WeightPartition.oppositeWallWeights (h : WeightPartition std M A L)
    (hc : ∀ P ∈ parabolicsWithLevi std M, OrientedWeights A L P.P)
    (P : LeviParabolic M) (hp : P ∈ parabolicsWithLevi std M)
    (Q : LeviParabolic M) (hq : Q ∈ parabolicsWithLevi std M)
    (T : Subgroup G) (ht : separatingLevis std M P Q = {T}) (β : Weight n) :
    β ∈ leviWeights A L T (P.P ⊓ T) ↔ -β ∈ leviWeights A L T (Q.P ⊓ T) := by
  have ht' : separatingLevis std M Q P = {T} := by
    rw [← ht]
    ext U
    exact and_congr_right fun _ => ne_comm
  rw [h.singleton hp hq ht, h.singleton hq hp ht']
  exact (hc P hp).exchange (hc Q hq) β

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {C : Conventions.{u,v} F E} {pair : Weight n → Pair.{u,v} F E}
    {cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous} {ι : Type*} [Fintype ι]

/-- Reflection of the scalar norm across the imaginary axis for arbitrary chambers. -/
theorem ReflectedBlockPairs.norm_reflected (h : ReflectedBlockPairs C L pair cont)
    (wt : ι → ClassicalTits.Lattice n) (part : WeightPartition std M A L)
    (hp : P ∈ parabolicsWithLevi std M) (hq : Q ∈ parabolicsWithLevi std M)
    (cp : OrientedWeights A L P.P) (cq : OrientedWeights A L Q.P) (s : ι → ℂ) :
    let r := normalizingFactor std M C (frameWeightData A L wt pair cont)
    ‖r (fun i => -conj (s i)) Q P‖ = ‖r s P Q‖ := by
  dsimp only
  rw [normalizingFactor_frameWeightData part _ _ _ _ _ hq hp,
    normalizingFactor_frameWeightData part _ _ _ _ _ hp hq, norm_prod, norm_prod]
  symm
  refine Finset.prod_equiv (Equiv.neg _) (cp.exchange cq) ?_
  intro β hβ
  obtain ⟨hr, hn⟩ := restricted_of_mem_nilradicalWeights (Finset.mem_sdiff.mp hβ).1
  have he : blockExponent wt (-β) (fun i => -conj (s i)) = conj (blockExponent wt β s) := by
    simp only [blockExponent, Pi.neg_apply, Int.cast_neg, map_sum, map_mul, map_intCast, neg_mul_neg]
  simp only [Equiv.neg_apply, he, (h β hr hn).norm_rankOneFactor]

end ArthurNormalization
end Langlands.Endoscopy.GenericIntertwining
