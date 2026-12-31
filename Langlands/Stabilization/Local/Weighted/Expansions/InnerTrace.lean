import Langlands.Stabilization.Local.Weighted.Expansions.RationalTwist
import Langlands.Stabilization.Local.Weighted.Expansions.TraceProjection

/-! # The dual integral on the actual untwisting fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open MeasureTheory HarmonicAnalysis BaseChange
open scoped _root_.CategoryTheory.MonObj PadicField.CanonicalLocalField

universe v

set_option maxHeartbeats 1200000 in
/-- With the two group measures fixed, choose the quotient and dual measures
for the projection onto a prescribed fibre, in base point coordinates. -/
def FibreTrace {G H D : Type} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    (i : G →* H) (q : H →* D) (j : G → H) (t : H) (d : D) : Prop :=
  ∃ (_ : IsTopologicalGroup G) (_ : NonarchimedeanGroup H) (_ : IsTopologicalGroup D)
    (_ : T2Space G) (_ : T2Space H) (_ : T2Space D)
    (_ : LocallyCompactSpace G) (_ : LocallyCompactSpace H) (_ : LocallyCompactSpace D)
    (_ : SecondCountableTopology G) (_ : SecondCountableTopology H) (_ : SecondCountableTopology D)
    (_ : TotallyDisconnectedSpace G) (_ : TotallyDisconnectedSpace H) (_ : TotallyDisconnectedSpace D),
    ∀ [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace D]
      [BorelSpace G] [BorelSpace H] [BorelSpace D]
      [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
      (dg : Measure G) [dg.IsHaarMeasure] (dh : Measure H) [dh.IsHaarMeasure],
    dh.IsMulRightInvariant ∧
    ∃ (dD : Measure D) (dκ : Measure (PontryaginDual D)),
    dD.IsHaarMeasure ∧ dκ.IsHaarMeasure ∧ LevelVolume i q dg dh dD ∧ IsDualHaar dD dκ ∧
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
      (ha : IsAdmissible ρ), ρ.IsIrreducible →
    ∃ hr : IsAdmissible (ρ.comp i), ∀ f : SchwartzBruhat H,
      ∃ (R : SchwartzBruhat G) (W : PontryaginDual D → SchwartzBruhat H),
        (∀ g, R g = f (j g)) ∧ (∀ κ h, W κ h = (κ (q h) : ℂ) * f h) ∧
        Integrable (fun κ => Character.distribution dh ρ ha (W κ) * (κ d : ℂ)⁻¹) dκ ∧
        (∫ κ, Character.distribution dh ρ ha (W κ) * (κ d : ℂ)⁻¹ ∂dκ) =
          twistedDistribution dg (ρ.comp i) hr (ρ t) R

set_option maxHeartbeats 3500000 in
/-- MW III.2.4(1) for the scheme fibre in the rational base-point chart. -/
def InnerTraceStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
    {G A H D : GroupScheme (Spec (CommRingCat.of F.Carrier))}
    (m : G ⟶ A) (hm : IsAdjointQuotient m) (i : G ⟶ H) (q : H ⟶ D)
    (j : G.X ⟶ H.X), IsQuasiSplit H → ∀ hd : IsTorus D, IsClosedSubgroup i →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    let S := CommRingCat.of F.Carrier
    let L := CommAlgCat.of S F.Carrier
    let R := (algSpec S).obj (.op L)
    letI : TopologicalSpace L := F.canonicalTopologicalData.topology
    letI := G.affinePointsTopologicalSpace L
    letI := H.affinePointsTopologicalSpace L
    letI := D.affinePointsTopologicalSpace L
    letI : IsCommMonObj D.X := hd.isCommMonObj
    ∀ (a : R ⟶ A.X) (d : R ⟶ D.X) (hR : IsTerminal R),
    IsPullback j (hR.from G.X) q.hom.hom d →
    (∀ (T : Over (Spec S)) (g x y : T ⟶ G.X),
      (g * x * hm.innerAction.act (hR.from T ≫ a) y) ≫ j =
        (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)) →
    (∀ u : R ⟶ D.X, ∃ (z : R ⟶ H.X) (n : ℤ),
      z ∈ (GroupScheme.center H).carrier R ∧ u = (z ≫ q.hom.hom) * d ^ n) →
    FibreTrace.{v} (G.affinePointsTarget i L) (H.affinePointsTarget q L)
      (fun g => g ≫ j) ((1 : R ⟶ G.X) ≫ j) d

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InnerTraceStatement
