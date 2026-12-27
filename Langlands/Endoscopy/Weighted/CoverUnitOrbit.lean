import Langlands.Endoscopy.Weighted.CentralProjection.ClassSumProof
import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedHaarProof
import Langlands.TraceFormula.CompactOpenOrbitalIntegral
import Langlands.Analysis.Local.QuotientMass

/-! # Partition of an integral orbit by covering orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection
open MeasureTheory QuotientIntegration
open scoped ENNReal

universe u v w x y z
variable {G : Type u} {H : Type v} [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  (j : H →* G) (T : Subgroup G) (a : G) (K : OpenSubgroup G) (J : OpenSubgroup H)

/-- The orbit of one point of the left quotient under the image of the
covering unit. -/
def unitPiece (k : G) : Set (LeftQuotient T) :=
  (fun h => rightTranslate T (j h) (leftQuotientMap T (a * k))) '' (J : Set H)

/-- Distinct covering orbits met by the integral orbit through `a`. -/
def unitPieces : Set (Set (LeftQuotient T)) := unitPiece j T a J '' (K : Set G)

namespace UnitPieces
variable {j T a K J}

theorem mem (k : G) : leftQuotientMap T (a * k) ∈ unitPiece j T a J k :=
  ⟨1, J.one_mem, by simp⟩

private theorem subset {k l : G} (q : LeftQuotient T) (hk : q ∈ unitPiece j T a J k)
    (hl : q ∈ unitPiece j T a J l) : unitPiece j T a J k ⊆ unitPiece j T a J l := by
  obtain ⟨h, hh, rfl⟩ := hk
  obtain ⟨g, hg, he⟩ := hl
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨g * (h⁻¹ * b), J.mul_mem hg (J.mul_mem (J.inv_mem hh) hb), ?_⟩
  dsimp only at he ⊢
  rw [map_mul, ← rightTranslate_mul, he, rightTranslate_mul, ← map_mul, mul_inv_cancel_left]

theorem disjoint : Pairwise (fun i l : unitPieces j T a K J => Disjoint i.val l.val) := by
  intro i l h
  obtain ⟨k, _, hk⟩ := i.property
  obtain ⟨b, _, hb⟩ := l.property
  rw [← hk, ← hb]
  exact Set.disjoint_left.mpr fun q hi hl => h (Subtype.ext
    (hk.symm.trans ((Set.Subset.antisymm (subset q hi hl) (subset q hl hi)).trans hb)))

variable (level : ∀ h, h ∈ J ↔ j h ∈ K)

include level in
theorem union : (⋃ i : unitPieces j T a K J, i.val) =
    compactOpenDoubleCoset T K (DoubleCoset.mk T K.toSubgroup a) := by
  rw [compactOpenDoubleCoset_mk]
  ext q
  constructor
  · intro hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    obtain ⟨k, hk, he⟩ := i.property
    rw [← he] at hi
    obtain ⟨b, hb, rfl⟩ := hi
    refine ⟨k * j b, K.mul_mem hk ((level b).mp hb), ?_⟩
    dsimp only
    rw [← mul_assoc]
    rfl
  · rintro ⟨k, hk, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨_, k, hk, rfl⟩, mem k⟩

variable [hj : j.range.Normal] {S : Subgroup H} (hs : IsStabilizer j T S a)

include level in
omit [IsTopologicalGroup G] in
private theorem slide {k : G} (hk : k ∈ K) {b : H} (hb : b ∈ J) :
    ∃ c ∈ J, j c = k * j b * k⁻¹ := by
  obtain ⟨c, hc⟩ := hj.conj_mem (j b) ⟨b, rfl⟩ k
  exact ⟨c, (level c).mpr (hc.symm ▸ K.mul_mem (K.mul_mem hk ((level b).mp hb)) (K.inv_mem hk)), hc⟩

include level in
theorem image {k : G} (hk : k ∈ K) : unitPiece j T a J k =
    rightTranslate T k '' (chart hs '' compactOpenQuotientOrbit S J) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, he⟩ := slide level hk hb
    refine ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, ?_⟩
    change leftQuotientMap T (a * j c * k) = leftQuotientMap T (a * k * j b)
    rw [he, mul_assoc a, inv_mul_cancel_right, mul_assoc]
  · rintro _ ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨c, hc, he⟩ := slide level (K.inv_mem hk) hb
    refine ⟨c, hc, ?_⟩
    change leftQuotientMap T (a * k * j c) = leftQuotientMap T (a * j b * k)
    rw [he, inv_inv, mul_assoc a k, ← mul_assoc k, mul_inv_cancel_left, mul_assoc]

variable [IsTopologicalGroup H]

include level hs in
theorem finite (hK : IsCompact (K : Set G)) (ho : IsOpenMap (chart hs)) :
    (unitPieces j T a K J).Finite := by
  classical
  have hop (i : unitPieces j T a K J) : IsOpen i.val := by
    obtain ⟨k, hk, he⟩ := i.property
    rw [← he, image level hs hk]
    exact (rightTranslate T k).isOpenMap _ (ho _ (isOpen_compactOpenQuotientOrbit S J))
  have hc : IsCompact (⋃ i : unitPieces j T a K J, i.val) := by
    rw [union level, compactOpenDoubleCoset_mk]
    exact hK.image ((leftQuotient_isOpenQuotientMap T).continuous.comp (continuous_const.mul continuous_id))
  obtain ⟨s, h⟩ := hc.elim_finite_subcover _ hop (Set.Subset.refl _)
  apply Set.finite_coe_iff.mp
  apply Set.finite_univ_iff.mp
  apply s.finite_toSet.subset
  intro i _
  obtain ⟨k, _, he⟩ := i.property
  have hi : leftQuotientMap T (a * k) ∈ i.val := he ▸ mem k
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (h (Set.mem_iUnion.mpr ⟨i, hi⟩))
  obtain ⟨hl, hq⟩ := Set.mem_iUnion.mp hl
  have hil : i = l := by
    by_contra hn
    exact Set.disjoint_left.mp (disjoint hn) hi hq
  exact hil.symm ▸ hl

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
  [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
  {ν : Measure (LeftQuotient T)} {ν' : Measure (LeftQuotient S)}

include level hs in
/-- The mass of the full orbit is the number of distinct pieces times
the mass of the unit orbit on the covering quotient. -/
theorem mass (hK : IsCompact (K : Set G)) (hc : Continuous j)
    (hn : NormalizedHaar.{w,u,x,v,y,z} j T S a ν ν')
    (hr : ∀ g, MeasurePreserving (rightTranslate T g) ν ν) :
    ν (compactOpenDoubleCoset T K (DoubleCoset.mk T K.toSubgroup a)) =
      (Nat.card (unitPieces j T a K J) : ℝ≥0∞) * ν' (compactOpenQuotientOrbit S J) := by
  classical
  obtain ⟨P⟩ := normalizedHaar j T S a ν ν' hs hn
  obtain ⟨ho, hp⟩ := matched_chart hc P hs
  let U := compactOpenQuotientOrbit S J
  have hu : IsOpen U := isOpen_compactOpenQuotientOrbit S J
  have hv : ν (chart hs '' U) = ν' U := by
    have he := (ho.isOpenMap _ hu).measurableSet
    have hc' := congrArg (fun m : Measure (LeftQuotient T) => m (chart hs '' U)) hp
    rw [Measure.restrict_apply he, Set.inter_eq_left.mpr (Set.image_subset_range _ _),
      Measure.map_apply ho.continuous.measurable he, Set.preimage_image_eq _ ho.injective] at hc'
    exact hc'.symm
  have part (i : unitPieces j T a K J) : MeasurableSet i.val ∧ ν i.val = ν' U := by
    obtain ⟨k, hk, he⟩ := i.property
    rw [← he, image level hs hk]
    have hm := ((rightTranslate T k).isOpenMap _ (ho.isOpenMap _ hu)).measurableSet
    refine ⟨hm, ?_⟩
    exact ((hr k).measure_preimage hm.nullMeasurableSet).symm.trans
      (by rw [Set.preimage_image_eq _ (rightTranslate T k).injective, hv])
  let := (finite level hs hK ho.isOpenMap).fintype
  rw [← union level, measure_iUnion disjoint (fun i => (part i).1), tsum_fintype]
  simp only [(fun i => (part i).2), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, U]

end UnitPieces
end Langlands.Endoscopy.Weighted.CentralProjection
