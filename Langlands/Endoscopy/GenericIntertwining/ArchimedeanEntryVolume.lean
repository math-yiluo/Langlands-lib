import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryBasis
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanQuotientTransport

/-! # Quotient volumes in independently chosen target coordinates -/

noncomputable section
set_option autoImplicit false
open Langlands.LinearLieGroup Langlands.RealReductive Module MeasureTheory MeasureTheory.Measure
open scoped NNReal
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S P' Q' : ParabolicPair R} {J K : Type*}

local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

/-- The entries at the target pull back under the representative to source entries up to sign. -/
def WeylLift.MovesEntries (b : WeylLift S Q) (e : J → Dual ℝ 𝔸) (f : K → Dual ℝ 𝔸) : Prop :=
  ∀ k, ∃ j, ∀ X, |f k (R.ad b.rep X)| = |e j X|

/-- Root bases with disjoint signed coordinates in a separating family of real entries. -/
structure EntryFrame (Q : ParabolicPair R) (e : J → Dual ℝ 𝔸) where
  bases : RootBases Q
  separates : ∀ (V : Submodule ℝ 𝔸) (x : V), (∀ j, (e j).comp V.subtype x = 0) → x = 0
  signed : SignedEntries e bases.vector

namespace EntryFrame

open WeylLift
variable {e : J → Dual ℝ 𝔸} {f : K → Dual ℝ 𝔸}
  (A : EntryFrame S e) (B : EntryFrame Q f) (r : ℝ≥0)
  (b : WeylLift S Q) (w : WeylLift P Q) [MeasurableSpace w.domain]

/-- The volume uses only the frame at the target of the arrow. -/
def volume : Measure w.domain := B.bases.rootVolume r (unitLift Q) w

omit [MeasurableSpace w.domain] in
theorem inversion_entries (hb : b.MovesEntries e f) :
    SignedEntries (fun k => (f k).comp w.reverseSpace.subtype) (A.bases.inversionBasis b w) := by
  let D := A.bases.inversionBasis b w
  choose g hg using fun i => (A.bases.mem_inversionBasis b w (D i)).mp (Set.mem_range_self i)
  have hi : Function.Injective g := by
    intro x y hxy
    apply D.injective
    apply Subtype.ext
    rw [← hg x, ← hg y, hxy]
  apply (A.signed.comp hi).of_abs
  intro k
  obtain ⟨j,hj⟩ := hb k
  refine ⟨j, fun i => ?_⟩
  change |f k (D i : 𝔸)| = |e j (A.bases.vector (g i))|
  rw [← hg i, hj]

theorem volume_eq (hb : b.MovesEntries e f) : B.volume r w = A.bases.rootVolume r b w := by
  have hu : (unitLift Q).MovesEntries f f := fun j => ⟨j, fun X => by
    change |f j (R.ad 1 X)| = _
    rw [R.ad_one]⟩
  have he := SignedEntries.addHaar_eq (B.separates w.reverseSpace)
    (B.inversion_entries _ w hu) (A.inversion_entries _ w hb)
  unfold volume RootBases.rootVolume
  rw [he]

theorem volume_unique (C : EntryFrame Q f) : B.volume r w = C.volume r w := by
  exact C.volume_eq B r (unitLift Q) w (fun j => ⟨j, fun X => by
    change |f j (R.ad 1 X)| = _
    rw [R.ad_one]⟩)

theorem laws [BorelSpace w.domain] (hr : r ≠ 0) :
    w.MeasureLaw (B.volume r w) ∧ B.volume r w ≠ 0 ∧ SigmaFinite (B.volume r w) ∧
      IsFiniteMeasureOnCompacts (B.volume r w) :=
  w.coordinateQuotient_laws (B.bases.inversionBasis (unitLift Q) w) r hr

theorem probability [BorelSpace w.domain] (he : w.inversions = ∅) :
    IsProbabilityMeasure (B.volume r w) :=
  w.coordinateQuotient_probability (B.bases.inversionBasis (unitLift Q) w) r he

theorem complement [BorelSpace w.domain] [MeasurableSpace w.complement] [BorelSpace w.complement]
    (hr : r ≠ 0) :
    let ν := (CoordinateHaar.measure (B.bases.inversionBasis (unitLift Q) w) r).map
      w.reverseExpHomeomorph
    IsHaarMeasure ν ∧ B.volume r w = w.quotientHaar w.hasOppositeRepresentatives ν :=
  w.coordinateQuotient_eq_complement _ r hr

theorem transport {w' : WeylLift P' Q'} [BorelSpace w.domain]
    [MeasurableSpace w'.domain] [BorelSpace w'.domain] (C : EntryFrame Q' e)
    (t : TransportSquare w w') (ht : t.right.MovesEntries f e) :
    MeasurePreserving t.domain (B.volume r w) (C.volume r w') := by
  rw [B.volume_eq C r t.right w' ht]
  exact t.measurePreserving B.bases r (unitLift Q) t.right (mul_one _).symm

variable (a : WeylLift P S) (c : WeylLift P Q)
  [MeasurableSpace a.domain] [BorelSpace a.domain]
  [MeasurableSpace b.domain] [BorelSpace b.domain]
  [MeasurableSpace c.domain] [BorelSpace c.domain]

/-- Only the second arrow moves the first set of inversion coordinates. -/
theorem product (hr : r ≠ 0) (hb : b.MovesEntries e f) (h : a.NoCancellation b)
    (z : P.zeroLeviSubgroup) (hz : c.rep = b.rep * a.rep * (z : G)) :
    ∃ p : Product a b c, MeasurePreserving p.chart
      ((A.volume r a).prod (B.volume r b)) (B.volume r c) := by
  rw [A.volume_eq B r b b hb, A.volume_eq B r b c hb]
  let p := h.product a.hasOppositeRepresentatives b.hasOppositeRepresentatives z hz
  let X := A.bases.inversionBasis (unitLift S) a
  let Y := A.bases.inversionBasis b b
  let Z := A.bases.inversionBasis b c
  let l := p.inversionSum h
  have he : ((X.prod Y).map l.toLinearEquiv).addHaar = Z.addHaar := by
    apply RootBases.addHaar_eq_of_subset
    rintro (i|i) <;> rw [Basis.map_apply, Basis.prod_apply]
    · obtain ⟨j,hj⟩ := (A.bases.mem_inversionBasis (unitLift S) a (X i)).mp (Set.mem_range_self i)
      change R.ad 1 (A.bases.vector j) = (X i : 𝔸) at hj
      rw [R.ad_one] at hj
      apply (A.bases.mem_inversionBasis b c _).mpr
      refine ⟨j, ?_⟩
      change _ = R.ad b.rep (X i : 𝔸) + 0
      rw [add_zero, hj]
    · obtain ⟨j,hj⟩ := (A.bases.mem_inversionBasis b b (Y i)).mp (Set.mem_range_self i)
      apply (A.bases.mem_inversionBasis b c _).mpr
      refine ⟨j, ?_⟩
      change _ = R.ad b.rep 0 + (Y i : 𝔸)
      rw [map_zero, zero_add, hj]
  have := CoordinateHaar.isAddHaarMeasure Y hr
  have := CoordinateHaar.isAddHaarMeasure Z hr
  refine ⟨p.oppositeProduct h, p.measurePreserving_expDomain h
    (μ := CoordinateHaar.measure X r) (η := CoordinateHaar.measure Y r)
    (ξ := CoordinateHaar.measure Z r) ⟨l.continuous.measurable, ?_⟩⟩
  change Measure.map l _ = _
  rw [CoordinateHaar.prod, CoordinateHaar.measure, Measure.map_smul _ l.continuous.measurable.aemeasurable,
    Basis.map_addHaar, he, l.toLinearEquiv.finrank_eq, CoordinateHaar.measure]

end EntryFrame
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
