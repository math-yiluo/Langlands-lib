import Langlands.Stabilization.Geometric.UnipotentRadicalSupport
import Langlands.Stabilization.Geometric.UnipotentOrbitalFiniteness

/-! # Conjugacy classes met by a unipotent radical translate -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

/-- The radical translate lies in the height domain and is locally unipotent.
Almost all of it lies in finitely many conjugacy classes, each attained on an
open set of parameters. -/
def UnipotentRadicalCellsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    (m : GlobalLeviEmbedding M G) (V : Finset (Place F)) (Z : GlobalCentralTorus G)
    (i : M.Index) (x : (M.component i).points),
    (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) → (M.component i).Unipotent x →
    ∀ (P U : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ (G.component (m.index i)).G)
      (l : (M.component i).G ⟶ P) (j : U ⟶ P),
      IsParabolicSubgroup p → IsRationalLeviSubgroup l → l ≫ p = m.map i →
      LeviSubgroup.IsGeometricUnipotentRadical j →
      letI (v : ↥V) : TopologicalSpace (U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
        U.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v.val))
      let k := G.indices V (m.index i)
      let H := Z.domain V k
      let Y := fun z : ∀ v : V, U.affinePoints (CommAlgCat.of F (AtPlace F v.val)) =>
        G.rationalAt V (m.index i) (rationalPoints.map (m.map i) x) *
          G.coefficientImage V (m.index i) (j ≫ p) z
      (∀ z, Y z ∈ H ∧ ∀ v, ((G.localGroup v.val).component (k v)).Unipotent (Y z v)) ∧
      (G.UnipotentRepresentatives V →
        ∀ [MeasurableSpace (∀ v : V, U.affinePoints (CommAlgCat.of F (AtPlace F v.val)))]
          [BorelSpace (∀ v : V, U.affinePoints (CommAlgCat.of F (AtPlace F v.val)))]
          (du : Measure (∀ v : V, U.affinePoints (CommAlgCat.of F (AtPlace F v.val))))
          [SigmaFinite du] [Measure.IsMulLeftInvariant du],
          ∃ s : Finset H, (∀ a ∈ s, m.HasOpenRadicalIntersection V i x
            {q | ∃ b : H, IsConj a b ∧ (⟨k, b.val⟩ : G.Points V) = q}) ∧
            ∀ᵐ z ∂du, ∃ a ∈ s, ∃ g : H, MulAut.conj g.val a.val = Y z)

end Langlands.Stabilization.Geometric
