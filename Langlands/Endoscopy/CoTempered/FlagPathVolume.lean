import Langlands.Endoscopy.CoTempered.FlagEntry
import Langlands.Endoscopy.CoTempered.FlagOrbitMap
import Langlands.Endoscopy.CoTempered.FlagVolumes

/-! # The source quotient measure at a later step of a rational flag path -/

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts
open GenericIntertwining Mixed Aubert.General Plancherel.StandardIntertwining

universe g
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
  {D E F : Parabolic G} (a : Lift D E) (c : Lift E F)

local instance domainMeasurable (U V : Subgroup G) :
    MeasurableSpace (QuotientSpace (U := U) V) := borel _
local instance domainBorel (U V : Subgroup G) :
    BorelSpace (QuotientSpace (U := U) V) := ⟨rfl⟩

/-- Every element of each radical lies in a compact open subgroup. -/
def CoveredPair {M : Subgroup G} (Q L : LeviParabolic M) : Prop :=
  (∀ x : Q.N, ∃ U : OpenSubgroup Q.N, IsCompact (U : Set Q.N) ∧ x ∈ U) ∧
  (∀ x : L.N, ∃ U : OpenSubgroup L.N, IsCompact (U : Set L.N) ∧ x ∈ U)

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem covered_preimage {U V : Subgroup G} (e : U ≃ₜ* V)
    (h : ∀ y : V, ∃ L : OpenSubgroup V, IsCompact (L : Set V) ∧ y ∈ L) (x : U) :
    ∃ L : OpenSubgroup U, IsCompact (L : Set U) ∧ x ∈ L := by
  obtain ⟨L,hL,hy⟩ := h (e x)
  exact ⟨L.comap e.toMonoidHom e.continuous, e.toHomeomorph.isClosedEmbedding.isCompact_preimage hL,
    hy⟩

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] in
theorem coveredAlong (h : CoveredPair E.toLevi c.pullback) :
    CoveredPair a.pullback (join a c).pullback :=
  ⟨covered_preimage (GroupTransport.subgroupEquiv (Continuous.innerConjugationEquiv a.rep)
    a.transports_pullback.radical) h.1,
   covered_preimage (GroupTransport.subgroupEquiv (Continuous.innerConjugationEquiv a.rep)
    (stepTarget a c).radical) h.2⟩

/-- The identity change from the ordinary quotient to the quotient at lift one. -/
def pairChart (U V : Subgroup G) :
    QuotientSpace (U := U) V ≃ₜ WeylQuotient U V 1 :=
  ambientEquivQuotient (ContinuousMulEquiv.refl G) (by
    intro x
    change x ∈ U ↔ (1 : G)⁻¹ * x * (1 : G)⁻¹⁻¹ ∈ U
    simp) (fun _ => Iff.rfl)

/-- Quotient Haar measure in the coordinates of the initial Levi. -/
def pairVolume {M : Subgroup G} (Q L : LeviParabolic M) (h : CoveredPair Q L) (m : ℝ≥0) :
    Measure (WeylQuotient Q.N L.N 1) :=
  (flagVolume K hK Q.N L.N Q.closed L.closed h.1 h.2 m).map (pairChart Q.N L.N)

/-- The scale on the domain of a single integral in the flag construction. -/
def arrowVolume (h : CoveredPair E.toLevi c.pullback) (m : ℝ≥0) : Measure c.domain :=
  (flagVolume K hK E.N c.pullback.N E.closed c.pullback.closed h.1 h.2 m).map
    (StandardIntegral.chart c)

theorem firstVolume (h : CoveredPair E.toLevi c.pullback) (m : ℝ≥0) :
    (pairVolume hK E.toLevi c.pullback h m).map c.transports_pullback.quotient =
      arrowVolume hK c h m := by
  unfold pairVolume arrowVolume
  rw [Measure.map_map c.transports_pullback.quotient.measurable (pairChart _ _).measurable]
  exact congrArg (fun f => (flagVolume K hK E.N c.pullback.N E.closed c.pullback.closed
    h.1 h.2 m).map f) (StandardIntegral.chart_comp c)

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] in
private theorem keep (ha : a.rep ∈ K) (x : G) :
    x ∈ K ↔ Continuous.innerConjugationEquiv a.rep x ∈ K := by
  change x ∈ K ↔ a.rep * x * a.rep⁻¹ ∈ K
  refine ⟨fun hx => K.mul_mem (K.mul_mem ha hx) (K.inv_mem ha), fun hx => ?_⟩
  change x ∈ K.toSubgroup
  simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
    K.mul_mem (K.inv_mem ha) (K.mul_mem hx ha)

local notation "e₀" => Continuous.innerConjugationEquiv a.rep
omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] in
private theorem chart_square :
    (stepWeyl a c) ∘ (pairChart a.pullback.N (join a c).pullback.N) =
      (StandardIntegral.chart c) ∘ (ambientEquivQuotient (e₀) a.transports_pullback.radical
        (stepTarget a c).radical) := by
  funext z
  induction z using Quotient.inductionOn with
  | h y => rfl

/-- A compact preceding representative transports the canonical mass exactly.
The measure on the original pair only sees the two successive pullbacks. -/
theorem laterVolume (ha : a.rep ∈ K) (h : CoveredPair E.toLevi c.pullback) (m : ℝ≥0) :
    (pairVolume hK a.pullback (join a c).pullback (coveredAlong a c h) m).map (stepWeyl a c) =
      arrowVolume hK c h m := by
  let h' := coveredAlong a c h
  have eq := map_flagVolume K (e₀) (keep a ha) a.transports_pullback.radical
    (stepTarget a c).radical (join a c).pullback.closed c.pullback.closed
    hK a.pullback.closed E.closed h'.1 h'.2 h.1 h.2 m
  unfold pairVolume arrowVolume
  rw [Measure.map_map (stepWeyl a c).measurable (pairChart _ _).measurable, chart_square,
    ← Measure.map_map (StandardIntegral.chart c).measurable (ambientEquivQuotient (e₀) a.transports_pullback.radical
        (stepTarget a c).radical).measurable, eq]

end Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts
