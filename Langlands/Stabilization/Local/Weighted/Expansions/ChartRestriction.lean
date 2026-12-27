import Langlands.Stabilization.Local.Weighted.Expansions.Untwisting
import Langlands.Stabilization.Local.Weighted.Expansions.WeilRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.ParabolicRestriction

/-! # From the untwisting chart to compact restriction -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- The inclusion intertwines the adjoint actions, and the extra directions
are represented by fixed vectors. -/
def FixedExtension {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (a : Module.End F V) (b : Module.End F W) : Prop :=
  ∃ l : V →ₗ[F] W, Function.Injective l ∧ (∀ x, b (l x) = l (a x)) ∧
    ∀ y, ∃ x, b (y - l x) = y - l x

/-- The level condition using the image of the compact open in the ambient
group, so that no identification of the stabilizers is required as input. -/
def StabilizerVolume {G H D : Type} [Group G] [Group H] [TopologicalSpace H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace D]
    {Z : Subgroup G} {T : Subgroup H} (i : G →* H) (q : H → D)
    (dz : Measure Z) (dt : Measure T) (dD : Measure D) : Prop :=
  ∃ K : OpenSubgroup T, IsCompact (K : Set T) ∧
    dt (K : Set T) = dz {z | i z.val ∈ Subtype.val '' (K : Set T)} *
      dD ((q ∘ Subtype.val) '' (K : Set T))

set_option maxHeartbeats 1800000 in
/-- Hypotheses for the rational point chart of III.2.3, with the geometric
regularity and Haar normalizations used in III.2.4. -/
structure RestrictionChart {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X H : SourceSpace F) (D : Type) [CommGroup D]
    [TopologicalSpace D] [MeasurableSpace D] where
  A : TwistExtension (rationalPoints.mapEquiv X.α) (rationalPoints H.G) D
  untwists : A.Untwists
  ordinary : rationalPoints.mapEquiv H.α = MulEquiv.refl _
  regular : ∀ p : Regular X.α, Nonempty (RegularModel H.α (A.j p.val))
  differential : ∀ p : Regular X.α, FixedExtension (adjointDifferential X.α p.val)
    (adjointDifferential H.α (A.j p.val))
  character : ∀ x, X.D.ω x = H.D.ω (A.i x)
  trivial : ∀ (p : Regular X.α) t, t ∈ (rationalTwist H.α).centralizer (A.j p.val) →
    H.D.ω t = 1
  dD : Measure D
  [haar : dD.IsHaarMeasure]
  ambient : LevelVolume A.i A.q X.D.dg H.D.dg dD
  stabilizer : ∀ p : Regular X.α, StabilizerVolume A.i A.q (X.D.full p).dh
    (H.D.full ⟨_, regular p⟩).dh dD

attribute [instance] RestrictionChart.haar

set_option maxHeartbeats 1800000 in
/-- Construct the comparison used in the compact and parabolic formulas.
The last assertion applies when the two centralizers have no extra rational
components. -/
def ChartRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X H : SourceSpace F}
    {D : Type} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    [T2Space D] [LocallyCompactSpace D] [H.D.dg.IsMulRightInvariant]
    (R : RestrictionChart X H D),
    ∃ C : CompactInclusion X H, C.i = R.A.i ∧ C.j = R.A.j ∧
      ∀ p : Regular X.α,
        neutralPoints (X.D.model p).i = (rationalTwist X.α).centralizer p.val →
        neutralPoints (H.D.model (C.point p)).i =
          (rationalTwist H.α).centralizer (C.point p).val →
        Nonempty (NeutralFactor C p (C.point p))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.ChartRestrictionStatement
