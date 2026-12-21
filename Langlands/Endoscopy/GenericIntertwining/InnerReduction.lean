import Langlands.Endoscopy.GenericIntertwining.InnerHaar
import Langlands.Endoscopy.GenericIntertwining.AdjacentReduction

/-! # From an integral on the full inner radical to a maximal coefficient step -/

noncomputable section
open MeasureTheory
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Endoscopy.GenericIntertwining.Refinement.FullRadical

open HarmonicAnalysis.SmoothWeakIntegral

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Q L U : Subgroup G} {D : OuterParabolic Q L U} {S T : Refinement D}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {N : Subgroup G} {χ : N →* ℂˣ}
  {w : Lift S.ambientParabolic T.ambientParabolic} {hw : w.rep ∈ L} {Y : Subgroup T.N}
  (c : FullRadical S T (⟨w.rep, hw⟩ : L) Y)
  (π : Representation ℂ S.M V) (hs : IsSmooth π) (η : Measure Y)

local notation "A₀" => SmoothRep.of π hs
local notation "B" => SmoothRep.pullback w.levi.symm A₀
local notation "uL" => (Subtype.mk w.rep hw : L)

/-- Only the inner integral at the identity is required. Its domain is the
whole target radical in the outer Levi. -/
def InnerIntegral (J : (S.inside A₀).representation.IntertwiningMap (T.inside B).representation) : Prop :=
  ∀ φ : S.inside A₀, HasIntegral (S.innerRep A₀) (c.innerMeasure η)
    (fun y : T.N.subgroupOf L => φ.1.1 (uL⁻¹ * y.val)) ((J φ).1.1 1)

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  (hT : Jacquet.Localization.IsLimitOfCompactSubgroups T.N)
  (K : Subgroup L) [CompactSpace K] (hk : (⟨w.rep, hw⟩ : L) ∈ K)

include hT hk in
/-- For a compact representative, testing the inner operator once per section
is equivalent to the full ambient integral formula for its induction. -/
theorem realizes_induce_iff
    (J : (S.inside A₀).representation.IntertwiningMap (T.inside B).representation) :
    w.Realizes π (w.quotientMeasure η) (induce J) ↔ c.InnerIntegral π hs η J := by
  let : MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) uL) := borel _
  let : BorelSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) uL) := ⟨rfl⟩
  have h := S.hasWeylIntegral_induce_iff T uL hT A₀ (w.quotientMeasure η) w.levi.symm J
  rw [half_of_compact (D := D) uL K hk, inv_one, Units.val_one, one_smul] at h
  refine h.symm.trans (forall_congr' fun φ => ?_)
  have hc := c.integral_iff (S.innerRep A₀) η φ.1.1 1 ((J φ).1.1 1)
  simp only [mul_one] at hc
  exact hc

include hT hk in
/-- A comparison on the inner Jacquet functionals gives a singleton reduction
of the induced segment. There is no separate ambient integral premise. -/
theorem reduces (hM : IsClosed (S.M : Set G))
    (J : (S.inside A₀).representation.IntertwiningMap (T.inside B).representation)
    (hi : c.InnerIntegral π hs η J)
    (o : JacquetCell N) (ω : Module.Dual ℂ (S.inside A₀)) (ω' : Module.Dual ℂ (T.inside B))
    (Ω : Whittaker.functionals N χ (S.ambientParabolic.ind π))
    (Ω' : Whittaker.functionals N χ (T.ambientParabolic.ind (w.act π)))
    (h : IsOuterJacquet (S := S) (A := A₀) o.long (χ.comp (Subgroup.inclusion o.le)) o.μ ω Ω.val)
    (h' : IsOuterJacquet (S := T) (A := B) o.long (χ.comp (Subgroup.inclusion o.le)) o.μ ω' Ω'.val)
    (C : ℂ) (hC : ∀ φ, C * ω' (J φ) = ω φ) :
    (⟨π, induce J, Ω, Ω'⟩ : w.Segment χ V).Reduces [C] := by
  let : MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) uL) := borel _
  let : BorelSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) uL) := ⟨rfl⟩
  have hR := (c.realizes_induce_iff π hs η hT K hk J).mpr hi
  refine ⟨induce J, ⟨WeylReduction.inner S T w hw π hs K hk hM hT (w.quotientMeasure η)
    J (induce J) ?_ hR o ω ω' Ω Ω' h h' C hC⟩⟩
  intro φ
  apply (c.integral_iff (S.innerRep A₀) η φ.1.1 1 ((J φ).1.1 1)).mpr
  simpa only [mul_one] using hi φ

end Langlands.Endoscopy.GenericIntertwining.Refinement.FullRadical
