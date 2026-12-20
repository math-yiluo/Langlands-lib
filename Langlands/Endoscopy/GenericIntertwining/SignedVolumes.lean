import Langlands.Endoscopy.GenericIntertwining.WeylCosetChart
import Langlands.Endoscopy.GenericIntertwining.SignedReduction
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Product normalization from root coordinates along signed moves -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory QuotientIntegration WeylProductCoordinates SignedPermutation ClassicalTable

universe u v z

/-- A measured space and a box of finite positive volume for each relative root.
An individual space may itself account for several field coordinates. -/
structure RootBoxes (m : ℕ) where
  space : Root m → Type z
  [measurable : ∀ i, MeasurableSpace (space i)]
  measure : ∀ i, Measure (space i)
  [sigmaFinite : ∀ i, SigmaFinite (measure i)]
  box : ∀ i, Set (space i)
  measurableSet : ∀ i, MeasurableSet (box i)
  positive : ∀ i, measure i (box i) ≠ 0
  finite : ∀ i, measure i (box i) ≠ ⊤

attribute [instance] RootBoxes.measurable RootBoxes.sigmaFinite

variable {m : ℕ} {G : Type u} [Group G] [TopologicalSpace G] {D E F : Parabolic G}
    {a : Lift D E} {b : Lift E F} {w : Lift D F}

namespace RootBoxes

/-- A parameterization of a single quotient, with representatives, a prescribed
measure and the inverse image of a distinguished set. -/
structure Chart (B : RootBoxes m) (I : Finset (Root m)) (a : Lift D E)
    [MeasurableSpace a.domain] (μ : Measure a.domain) (S : Set a.domain) where
  rep : (∀ i : I, B.space i) → E.N
  covers : Function.Surjective (fun t => leftQuotientMap a.kernel (rep t))
  preserves : MeasurePreserving (fun t => leftQuotientMap a.kernel (rep t))
    (Measure.pi (fun i : I => B.measure i)) μ
  preimage : (fun t => leftQuotientMap a.kernel (rep t)) ⁻¹' S =
    Set.pi Set.univ (fun i : I => B.box i)

variable {B : RootBoxes m} {I : Finset (Root m)} [MeasurableSpace a.domain]
    {μ : Measure a.domain} {S : Set a.domain} (c : B.Chart I a μ S)

include c in
theorem Chart.volume (hS : MeasurableSet S) : μ S = ∏ i ∈ I, B.measure i (B.box i) := by
  rw [← c.preserves.map_eq, Measure.map_apply c.preserves.measurable hS,
    c.preimage, Measure.pi_pi, Finset.prod_coe_sort (s := I) (f := fun i => B.measure i (B.box i))]

include c in
theorem Chart.finite (hS : MeasurableSet S) : μ S ≠ ⊤ := by
  rw [c.volume hS]
  exact ENNReal.prod_ne_top fun i _ => B.finite i

include c in
theorem Chart.positive (hS : MeasurableSet S) : μ S ≠ 0 := by
  rw [c.volume hS]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => B.positive i

include c in
theorem Chart.sfinite : SFinite μ := by
  rw [← c.preserves.map_eq]
  infer_instance

include c in
theorem Chart.probability_of_empty (he : I = ∅) : IsProbabilityMeasure μ := by
  constructor
  rw [← c.preserves.map_eq, Measure.map_apply c.preserves.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.pi_univ, Finset.prod_coe_sort (s := I)
      (f := fun i => B.measure i Set.univ), he, Finset.prod_empty]

/-- Representatives in the overlap prove the middle radical factorization. -/
theorem Chart.factorsThrough (h : ∀ t, c.rep t ∈ b.overlap) : a.FactorsThrough b := by
  intro n
  obtain ⟨t, ht⟩ := c.covers (leftQuotientMap a.kernel n)
  exact ⟨n * (c.rep t)⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact ht),
    c.rep t, h t, by rw [inv_mul_cancel_right]⟩

include c in
/-- Translate the one finite volume to a neighborhood of every coset. -/
theorem Chart.locallyFinite [IsTopologicalGroup G] [BorelSpace a.domain]
    (hs : IsOpen S) (h1 : leftQuotientMap a.kernel 1 ∈ S)
    (hμ : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  induction x using Quotient.inductionOn with
  | h n =>
    let T := rightTranslate a.kernel n⁻¹
    have hn : T (Quotient.mk _ n) ∈ S := by
      change leftQuotientMap a.kernel (n * n⁻¹) ∈ S
      rwa [mul_inv_cancel]
    refine ⟨T ⁻¹' S, (hs.preimage T.continuous).mem_nhds hn, ?_⟩
    have he := Measure.map_apply (μ := μ) (hμ n⁻¹).measurable hs.measurableSet
    rw [(hμ _).map_eq] at he
    exact he ▸ (lt_top_iff_ne_top.mpr (c.finite hs.measurableSet))

end RootBoxes

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace b.domain] [BorelSpace b.domain]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {U : Subgroup G} {χ : U →* ℂˣ}
    {p : LiftProduct a b w} {X : w.Segment χ V} {v σ : SignedPermutation m} {r : Root m}
    {μ : Measure a.domain} {ν : Measure b.domain} {ξ : Measure w.domain}

/-- Calibrate a split by assigning independent root coordinates to its three
quotient measures. Only the first coordinate representatives must land in
the overlap. The parameterizations need not commute with multiplication. -/
theorem LiftProduct.Split.calibrated_of_boxes (q : p.Split X)
    (move : MaximalMove v σ r) (hD : IsClosed (D.M : Set G))
    (hF : Jacquet.Localization.IsLimitOfCompactSubgroups F.N) (hle : w.kernel ≤ b.kernel)
    (K : OpenSubgroup G) (B : RootBoxes.{z} m)
    (ca : B.Chart (inversions v) a μ (firstPatch a b K))
    (cb : B.Chart {r} b ν (patch b K.toSubgroup))
    (cw : B.Chart (inversions σ) w ξ (patch w K.toSubgroup))
    (ha : ∀ t, ca.rep t ∈ b.overlap)
    (hμ : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ)
    (hν : ∀ g : F.N, MeasurePreserving (rightTranslate b.kernel g) ν ν)
    (hξ : ∀ g : F.N, MeasurePreserving (rightTranslate w.kernel g) ξ ξ)
    (hX : X.Integral ξ) (hl : q.left.Integral μ) (hr : q.right.Integral ν) :
    q.Calibrated := by
  have hf := ca.factorsThrough ha
  have hA := (exists_sections hf K).1
  have hB := patch_open b K.toSubgroup K.isOpen
  have hC := patch_open w K.toSubgroup K.isOpen
  have hvol : ξ (patch w K.toSubgroup) = μ (firstPatch a b K) * ν (patch b K.toSubgroup) := by
    rw [ca.volume hA.measurableSet, cb.volume hB.measurableSet, cw.volume hC.measurableSet,
      move.inversions_eq.1, Finset.prod_insert move.inversions_eq.2, Finset.prod_singleton, mul_comm]
  have hm := ca.locallyFinite hA ⟨1, (overlapSubgroup b K).one_mem, rfl⟩ hμ
  have hn := cb.locallyFinite hB ⟨1, K.one_mem, rfl⟩ hν
  have ht := cw.locallyFinite hC ⟨1, K.one_mem, rfl⟩ hξ
  obtain ⟨c, _, _, hc⟩ := p.exists_measurePreserving hf hle hF μ ν ξ hμ hν hξ K
    (cw.positive hC.measurableSet) (cw.finite hC.measurableSet) hvol
  exact ⟨hD, c, _, _, _, μ, ν, ξ, ca.sfinite, cb.sfinite, hc, hX, hl, hr⟩

end Langlands.Endoscopy.GenericIntertwining
