import Langlands.Stabilization.Local.Weighted.Expansions.InnerOrbit
import Langlands.Stabilization.Local.Weighted.Expansions.TemperedRestriction

/-! # The spectral restriction map for an inner space -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open BaseChange MeasureTheory HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj PadicField.CanonicalLocalField

universe u v

set_option maxHeartbeats 1200000 in
/-- The point groups with their given topologies support spectral restriction,
with irreducibility for nonzero restrictions and surjectivity on tempered spans. -/
def FibreCharacterImage {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (θ : G ≃* G) (i : G →* H) (t : H) : Prop :=
  ∃ (_ : IsTopologicalGroup G) (_ : NonarchimedeanGroup H) (_ : T2Space G) (_ : T2Space H)
    (_ : LocallyCompactSpace G) (_ : LocallyCompactSpace H)
    (_ : SecondCountableTopology G) (_ : SecondCountableTopology H)
    (_ : TotallyDisconnectedSpace G) (_ : TotallyDisconnectedSpace H),
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
      [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
      [MeasurableSpace (H ⧸ Subgroup.center H)] [BorelSpace (H ⧸ Subgroup.center H)]
      (dg : Measure G) [dg.IsHaarMeasure] (dh : Measure H) [dh.IsHaarMeasure],
    (∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V),
      IsAdmissible ρ → ρ.IsIrreducible → ∃ hr : IsAdmissible (ρ.comp i),
        twistedDistribution dg (ρ.comp i) hr (ρ t) ≠ 0 → Representation.IsIrreducible (ρ.comp i)) ∧
    ∃! L : Submodule.span ℂ (ambientCharacters.{u,v} dh) →ₗ[ℂ] Distribution G,
      LinearMap.range L = twistedSpectrum.{u,v} dg θ ∧
      (∀ (V : Type v) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
        (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible),
        ∃ hr : IsAdmissible (ρ.comp i),
          L ⟨Character.distribution dh ρ ha, Submodule.subset_span
            (show Character.distribution dh ρ ha ∈ ambientCharacters.{u,v} dh from
              ⟨V, _, _, ρ, ha, hi, rfl⟩)⟩ = twistedDistribution dg (ρ.comp i) hr (ρ t)) ∧
      ∀ (dgZ : Measure (G ⧸ Subgroup.center G)) [dgZ.IsHaarMeasure]
        (dhZ : Measure (H ⧸ Subgroup.center H)) [dhZ.IsHaarMeasure],
        Submodule.map L (Submodule.span ℂ (temperedGenerators.{u,v} dh dhZ)) =
          twistedTempered.{u,v} dg dgZ θ

set_option maxHeartbeats 3500000 in
/-- The extension of III.2.3 can be chosen with the spectral map of
III.2.4(2), including its tempered specialization. -/
def InnerSpectrumStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {G A : GroupScheme (Spec (CommRingCat.of F.Carrier))}
    (m : G ⟶ A) (hm : IsAdjointQuotient m), IsQuasiSplit G →
    let S := CommRingCat.of F.Carrier
    let L := CommAlgCat.of S F.Carrier
    let R := (algSpec S).obj (.op L)
    letI : TopologicalSpace L := F.canonicalTopologicalData.topology
    letI := G.affinePointsTopologicalSpace L
    ∀ a : R ⟶ A.X,
      ∃ (H D : GroupScheme (Spec S)) (i : G ⟶ H) (q : H ⟶ D)
        (d : R ⟶ D.X) (j : G.X ⟶ H.X) (hR : IsTerminal R),
        IsQuasiSplit H ∧ IsTorus D ∧ IsClosedSubgroup i ∧
        (SubgroupFunctor.range i).IsNormal ∧
        RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q ∧
        IsPullback j (hR.from G.X) q.hom.hom d ∧
        (∀ (T : Over (Spec S)) (g x y : T ⟶ G.X),
          (g * x * hm.innerAction.act (hR.from T ≫ a) y) ≫ j =
            (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)) ∧
        (∀ u : R ⟶ D.X, ∃ h : R ⟶ H.X, h ≫ q.hom.hom = u) ∧
        (∀ u : R ⟶ D.X, ∃ (z : R ⟶ H.X) (n : ℤ),
          z ∈ (GroupScheme.center H).carrier R ∧ u = (z ≫ q.hom.hom) * d ^ n) ∧
        letI := H.affinePointsTopologicalSpace L
        FibreCharacterImage.{u,v} (hm.innerAction.pointAut R a) (G.affinePointsTarget i L)
          ((1 : R ⟶ G.X) ≫ j)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InnerSpectrumStatement
