import Langlands.Stabilization.Geometric.UnipotentRadicalAverages
import Langlands.GroupScheme.Rational.LeviRetraction

/-! # Parabolic coordinates in central height domains -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Aubert.General Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u

namespace Langlands.Stabilization.Geometric

open Descent Langlands.TraceFormula.Ordinary.RationalTest OrbitalLift

attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_secondCountable place_locallyCompact component_secondCountable

/-- The actual intersections of the rational parabolic and Levi with a central
height domain have continuous semidirect coordinates. The smaller Levi height
domain embeds as a closed subgroup inducing all the same conjugations. -/
def UnipotentParabolicCoordinatesStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    (m : GlobalLeviEmbedding M G) (V : Finset (Place F))
    (Z : GlobalCentralTorus G) (W : GlobalCentralTorus M),
    m.Center Z W → (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) →
    ∀ (i : M.Index) (D : GroupScheme (Spec (CommRingCat.of F)))
      (p : D ⟶ (G.component (m.index i)).G) (l : (M.component i).G ⟶ D),
      IsParabolicSubgroup p → IsRationalLeviSubgroup l → l ≫ p = m.map i →
      let A := W.domain V (M.indices V i)
      let H := Z.domain V (G.indices V (m.index i))
      let image := G.coefficientImage V (m.index i) (m.map i)
      ∃ (N : GroupScheme (Spec (CommRingCat.of F))) (n : N ⟶ D) (q : D ⟶ (M.component i).G),
        LeviSubgroup.IsGeometricUnipotentRadical n ∧ IsIso (subgroupMultiplication l n) ∧
        l ≫ q = 𝟙 _ ∧
        letI (v : ↥V) : TopologicalSpace (N.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
          N.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v.val))
        ∃ P L U : Subgroup H,
          (∀ a : H, a ∈ P ↔ a.val ∈ Set.range (G.coefficientImage V (m.index i) p)) ∧
          (∀ a : H, a ∈ L ↔ a.val ∈ Set.range image) ∧
          IsClosed (P : Set H) ∧ IsClosed (L : Set H) ∧ IsClosed (U : Set H) ∧
          (∃ h : IsSemidirectDecomposition P L U, Continuous h.projection ∧
            ∀ (a : P) z, (a : H).val = G.coefficientImage V (m.index i) p z →
              (h.projection a : H).val = G.coefficientImage V (m.index i) (q ≫ m.map i) z) ∧
          (∃ j : A →* L, IsClosedEmbedding j ∧
            (∀ (a : A) z, a.val = M.coefficientImage V i (𝟙 _) z → (j a : H).val = image z) ∧
            (∀ (a : A) x, a.val = M.rationalAt V i x → (j a : H).val =
              G.rationalAt V (m.index i) (rationalPoints.map (m.map i) x)) ∧
            ∀ b : L, ∃ a : A, ∀ d : L, b⁻¹ * d * b = (j a)⁻¹ * d * j a) ∧
          ∃ e : (∀ v : V, N.affinePoints (CommAlgCat.of F (AtPlace F v.val))) ≃ₜ* U,
            ∀ z, (e z : H).val = G.coefficientImage V (m.index i) (n ≫ p) z

end Langlands.Stabilization.Geometric
