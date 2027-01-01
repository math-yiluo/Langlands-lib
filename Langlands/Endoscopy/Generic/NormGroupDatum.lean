import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows
import Langlands.Endoscopy.Tempered.NormProductStatement
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! # Twisted orbital data on the full strong norm locus -/

namespace Langlands.Endoscopy.Generic
open _root_.AlgebraicGeometry GroupScheme SimultaneousTransfer Tempered Tempered.DirectProduct TraceFormula MeasureTheory
open scoped _root_.CategoryTheory.MonObj PointInstances
universe u g r

set_option maxHeartbeats 1200000 in
/-- Identify the two strong index sets and the rational transversals in
arbitrary continuous group coordinates. Construct the source measures on
the full strong locus, allowing rows with no rational match. -/
def NormGroupDatumStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (Λ : Geometry F),
    letI := isAffine_of_isAffineHom Λ.G.X.hom
    Λ.UniqueClass ∧ (∀ y, Λ.Strong y ↔ Λ.norm.Strong (Λ.aux.project y)) ∧
    ∃ e : Λ.index ≃ ↥(Λ.norm.rows Λ.aux),
      (∀ i, (e i).val.val = i.val) ∧
      (∀ i y, Λ.Matches i.val y ↔ y ∈ Λ.norm.locus Λ.aux (e i).val) ∧
      ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        (θ : G ≃ₜ* G) (ρ : G ≃ₜ* Λ.source), (∀ x, ρ (θ x) = Λ.aut (ρ x)) →
        let N := fun i : Λ.index => fun y : G => Λ.Matches i.val (ρ y)
        let ϑ := θ.toMulEquiv.toMonoidHom
        (∀ {R : Λ.index → Type r} (rep : ∀ i, R i → G),
          IsClassSystem ϑ N rep ↔ ∀ i, Weighted.MatchingRepresentatives (rationalTwist Λ.θ) ⊤
            (Λ.norm.locus Λ.aux (e i).val) (fun j => ρ (rep i j))) ∧
        (∀ i y, N i y → AbelianStabilizer ϑ y ∧ IsClosed (TwistedOrbit θ y)) ∧
        ∀ [MeasurableSpace G] [BorelSpace G]
          (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (Δ : Λ.index → G → ℂ),
          ∃ D : TwistedTransferDatum.{g,u,u} G ϑ Λ.index,
            D.factor = Δ ∧ IsClassSystem ϑ N D.rep ∧ D.IsNormalized dg

end Langlands.Endoscopy.Generic
