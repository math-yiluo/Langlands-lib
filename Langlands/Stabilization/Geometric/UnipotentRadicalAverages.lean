import Langlands.Stabilization.Geometric.UnipotentRadicalCells
import Langlands.Stabilization.Geometric.UnipotentInducedMeasure
import Langlands.Stabilization.Geometric.ParabolicOrbitalMeasure
import Langlands.Stabilization.Geometric.LeviOrbitProduct

/-! # The radical measure of an unipotent constant term -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global MeasureTheory
open Langlands.Aubert.General MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent GeometricTests Langlands.TraceFormula.Ordinary.RationalTest OrbitalLift

attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact partTopology place_secondCountable place_locallyCompact
  component_secondCountable

/-- Given parabolic coordinates, an embedded Levi orbit and a constant-term
formula on that orbit, compact averaging defines a radical measure. Its absolute
convergence on the tests follows from the target orbital ratios. -/
def UnipotentRadicalAveragesStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (I : LeviInduction A) {B : Type t} (Q : I.M.D.UnipotentLifts B) (y : B),
    (Q.rep y).s = 1 → A.G.UnipotentRepresentatives A.V →
    ∀ (hb : UnipotentBoundedStatement.{u})
      [Fintype ↥(UnipotentIndices A.G A.V (I.targetIndex Q y))],
      UnipotentIndices.Ratios A.D (I.targetIndex Q y) hb A.T.arch →
      let i := (Q.rep y).i
      let a := I.M.G.indices I.M.V i
      let b := A.G.indices A.V (I.targetIndex Q y)
      let L := I.M.Z.domain I.M.V a
      let G := A.Z.domain A.V b
      letI := borel L
      letI := borel G
      ∀ [IsFiniteMeasureOnCompacts (Q.measure y).image]
        {P M U K : Subgroup G} [LocallyCompactSpace M] [LocallyCompactSpace U]
        (h : IsSemidirectDecomposition P M U), Continuous h.projection → IsClosed (P : Set G) →
        IsCompact (K : Set G) → (∀ g : G, ∃ p : P, ∃ k ∈ K, (p : G) * k = g) →
        (∀ m : M, modularCharacter m = 1) → (∀ u : U, modularCharacter u = 1) →
        ∀ (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
          (du : Measure U) [du.IsHaarMeasure] (dk : Measure K) [dk.IsHaarMeasure]
          (j : L →* M), IsClosedEmbedding j →
          (∀ m : M, ∃ l : L, ∀ c : L, m⁻¹ * j c * m = j (l⁻¹ * c * l)) →
          (j (Q.rep y).heightPoint : G).val = A.G.rationalAt A.V (I.targetIndex Q y)
            (rationalPoints.map (I.embedding.map i) (Q.rep y).x) →
          ∀ (D N : GroupScheme (Spec (CommRingCat.of F)))
            (p : D ⟶ (A.G.component (I.targetIndex Q y)).G)
            (l : (I.M.G.component i).G ⟶ D) (n : N ⟶ D),
            IsParabolicSubgroup p → IsRationalLeviSubgroup l → l ≫ p = I.embedding.map i →
            LeviSubgroup.IsGeometricUnipotentRadical n →
            letI (v : ↥A.V) : TopologicalSpace (N.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
              N.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v.val))
            ∀ (e : (∀ v : A.V, N.affinePoints (CommAlgCat.of F (AtPlace F v.val))) ≃ₜ* U),
              (∀ z, (e z : G).val = A.G.coefficientImage A.V (I.targetIndex Q y) (n ≫ p) z) →
              (∀ f g, I.constantTerm f g → ∀ c : L, IsConj (Q.rep y).heightPoint c →
                g.val ⟨a, c⟩ = ∫ u : U, ∫ k : K,
                  f.val ⟨b, (k : G)⁻¹ * ((j c : G) * (u : G)) * (k : G)⟩ ∂dk ∂du) →
              let ρ := parabolicMeasure ((Q.measure y).image.map j) du dk
              (∃ R : I.RadicalMeasure Q y, R.measure = ρ) ∧
                ∀ f : A.T.space, Integrable (fun c : G => f.val ⟨b, c⟩) ρ

end Langlands.Stabilization.Geometric
