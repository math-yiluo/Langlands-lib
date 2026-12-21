import Langlands.Endoscopy.GenericIntertwining.RationalLevel
import Langlands.Endoscopy.GenericIntertwining.SignedComplements

/-! # Calibration of maximal steps by root coordinates on rational points -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory QuotientIntegration WeylProductCoordinates SignedPermutation ClassicalTable
open Induction

universe u v z

section General

variable {G : Type u} [Group G] [TopologicalSpace G] {D E F : Parabolic G}
    {a : Lift D E} {b : Lift E F} {w : Lift D F} {m : ℕ}

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {U : Subgroup G} {χ : U →* ℂˣ}
    {p : LiftProduct a b w} {X : w.Segment χ V} {v σ : SignedPermutation m} {r : Root m}

/-- For a representative in the chosen level, the first patch can be
measured using the same subgroup as the second and composite patches. -/
theorem LiftProduct.Split.calibrated_of_overlap (q : p.Split X)
    (move : MaximalMove v σ r) (hM : IsClosed (D.M : Set G))
    (hD : Jacquet.Localization.IsLimitOfCompactSubgroups D.N)
    (hE : Jacquet.Localization.IsLimitOfCompactSubgroups E.N)
    (hF : Jacquet.Localization.IsLimitOfCompactSubgroups F.N)
    (K : OpenSubgroup G) (B : RootBoxes.{z} m)
    (ca : B.Complement (inversions v) a K.toSubgroup)
    (cb : B.Complement {r} b K.toSubgroup) (cw : B.Complement (inversions σ) w K.toSubgroup)
    (hb : b.rep ∈ K) (hle : w.kernel ≤ b.kernel) (hover : ca.group ≤ b.overlap)
    (hπ : IsSmooth X.π) (hl : a.RadicalIntegral X.π ca.measure q.first)
    (hr : b.RadicalIntegral (a.act X.π) cb.measure q.second)
    (hX : w.RadicalIntegral X.π cw.measure X.J) :
    q.Calibrated := by
  let : MeasurableSpace a.domain := borel _
  let : MeasurableSpace b.domain := borel _
  let : MeasurableSpace w.domain := borel _
  let : BorelSpace a.domain := ⟨rfl⟩
  let : BorelSpace b.domain := ⟨rfl⟩
  let : BorelSpace w.domain := ⟨rfl⟩
  have hK : K.toSubgroup = K.toSubgroup.comap (MulAut.conj b.rep).toMonoidHom := by
    ext x
    change x ∈ K ↔ b.rep * x * b.rep⁻¹ ∈ K
    refine ⟨fun hx => K.mul_mem (K.mul_mem hb hx) (K.inv_mem hb), fun hx => ?_⟩
    simpa [mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem hb) hx) hb
  refine q.calibrated_of_boxes move hM hF hle K B
    (ca.chart (ca.firstPatch_eq K hK hover)) (cb.chart rfl) (cw.chart rfl)
    (fun t => hover (ca.param t).property)
    (Lift.quotientMeasure_invariant ca.complement hE _)
    (Lift.quotientMeasure_invariant cb.complement hF _)
    (Lift.quotientMeasure_invariant cw.complement hF _) ?_ ?_ ?_
  · exact ⟨hπ, (Lift.realizes_iff_radicalIntegral cw.complement hD _ _ _).mpr hX⟩
  · exact ⟨hπ, (Lift.realizes_iff_radicalIntegral ca.complement hD _ _ _).mpr hl⟩
  · exact ⟨isSmooth_comp _ a.levi.symm.continuous hπ,
      (Lift.realizes_iff_radicalIntegral cb.complement hE _ _ _).mpr hr⟩

end General

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable {K : OpenSubgroup (RationalPoint k G.X)} {m : ℕ}
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}

/-- Coordinates on the actual intersection of the target radical and the
transported opposite source radical, with the Haar measure and its level set. -/
structure Coordinates (B : RootBoxes m) (I : Finset (Root m))
    (a : Lift (datum χ) (datum ψ)) (K : OpenSubgroup Γ) where
  [measurable : MeasurableSpace (complement a)]
  [borel : BorelSpace (complement a)]
  measure : Measure (complement a)
  [haar : measure.IsHaarMeasure]
  param : (∀ j : I, B.space j) → complement a
  onto : Function.Surjective param
  preserves : MeasurePreserving param (Measure.pi (fun j : I => B.measure j)) measure
  box : (fun t => ((param t : (datum ψ).N) : Γ)) ⁻¹' (K : Set Γ) =
    Set.pi Set.univ (fun j : I => B.box j)

/-- Produce a measured complementary subgroup including the level factorization. -/
def Coordinates.toComplement {B : RootBoxes m} {I : Finset (Root m)}
    (c : Coordinates B I a K) (L : Level i K)
    (hs : OnTorus i (moved χ a.rep)) (ht : OnTorus i ψ) : B.Complement I a K.toSubgroup :=
  let _ := L.reductive.smooth
  { group := complement a
    complement := closedComplement a (centralizer_eq L a hs ht)
    measurable := c.measurable
    borel := c.borel
    measure := c.measure
    haar := c.haar
    param := c.param
    onto := c.onto
    preserves := c.preserves
    box := c.box
    level := factors_at_level a (splitsAlong L a hs ht) }

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ}
    {p : LiftProduct a b w} {X : w.Segment ρ V}
    {v σ : SignedPermutation m} {r : Root m}

/-- The radical formulas are taken with respect to the measures in the
coordinates. Their measurability structures are the specified Borel ones. -/
def Coordinates.Integrates {B : RootBoxes m} {I : Finset (Root m)} (c : Coordinates B I a K)
    (π : Representation ℂ (datum χ).M V)
    (J : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π))) : Prop :=
  let _ := c.measurable
  a.RadicalIntegral π c.measure J

/-- Calibration from the root measures on rational points. -/
theorem calibrated (q : p.Split X) (move : MaximalMove v σ r) (L : Level i K)
    (ha : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ)
    (hb : OnTorus i (moved ψ b.rep)) (hξ : OnTorus i ξ)
    (hb' : OnTorus i (moved ξ b.rep⁻¹)) (hw : OnTorus i (moved χ w.rep))
    (hd : IsDistanceAdditive (moved χ a.rep) ψ (moved ξ b.rep⁻¹)) (hK : b.rep ∈ K)
    (B : RootBoxes.{z} m) (ca : Coordinates B (inversions v) a K)
    (cb : Coordinates B {r} b K) (cw : Coordinates B (inversions σ) w K)
    (hπ : IsSmooth X.π) (hl : ca.Integrates X.π q.first)
    (hr : cb.Integrates (a.act X.π) q.second) (hX : cw.Integrates X.π X.J) :
    q.Calibrated := by
  let _ := L.reductive.smooth
  let _ : SecondCountableTopology k := Aubert.General.localField_secondCountableTopology k
  let _ : SecondCountableTopology Γ := Aubert.General.rationalPoint_secondCountableTopology k G
  exact q.calibrated_of_overlap move (levi_isClosed χ)
    (compact_containment L.reductive χ) (compact_containment L.reductive ψ)
    (compact_containment L.reductive ξ) K B (ca.toComplement L ha hψ)
    (cb.toComplement L hb hξ) (cw.toComplement L hw hξ) hK (kernel_le a b p hd)
    (complement_le_overlap a b (centralizer_eq L a ha hψ)
      (centralizer_eq L (reverse b) hb' hψ) hd) hπ hl hr hX

end RationalWeyl

end Langlands.Endoscopy.GenericIntertwining
