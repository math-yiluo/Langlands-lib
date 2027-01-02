import Langlands.Endoscopy.Cover.Levi.SplittingComparison
import Langlands.Endoscopy.Cover.Levi.OrbitLimit

/-! # Geometric specializations at a maximal torus and the whole group -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

/-- For a maximal torus the two reductions simply reindex the full root datum
of the cover. For the identity inclusion every relative index set is empty. -/
def LeviGeometricEndpointsStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI := hG.isAffineHom
    (∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
      (hi : IsMaximalTorus i),
      letI := hi.1.isConnectedReductive_of_fieldSplitting.isAffineHom
      IsLeviAbelianization (A := S) (𝟙 S.toGrp) ∧
      IsLargestCentralSubtorus (Z := S) (𝟙 S.toGrp) ∧
      leviTorusMap (S := S) (A := S) (𝟙 S.toGrp) (𝟙 S.toGrp) = 𝟙 S ∧
      ∃ (h : IsTwistedLevi i) (hj : IsMaximalTorus (T := S) (𝟙 S.toGrp)),
      ∀ hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp,
        rootFinset K (T := S) (𝟙 S.toGrp) = ∅ ∧ leviWeylGroup K hj = ⊥ ∧
        leviComplement K (S := S) i (𝟙 S.toGrp) = rootFinset K i ∧
        Nonempty (LeviCoverDiagram K h hj (𝟙 S.toGrp) (𝟙 S.toGrp) (𝟙 S)) ∧
        ∀ D : LeviCoverDiagram K h hj (𝟙 S.toGrp) (𝟙 S.toGrp) (𝟙 S),
          let C := CoverDatum.ofRootSet D.split D.stable
          let R := CoverDatum.ofRoots hG hi hs
          (∀ α, (D.π α).val = {α}) ∧
          (∀ β : ↥(rootFinset K (T := S) (𝟙 S.toGrp ≫ i)),
            leviWeightMultiplicity K (Z := S) (𝟙 S.toGrp ≫ i) β.val = 1) ∧
          ∃ (c : ↥(leviComplement K (S := S) i (𝟙 S.toGrp)) ≃ ↥(rootFinset K i))
            (o : ↥(leviOrbitSet K i hj) ≃ ↥(rootFinset K i))
            (b : ↥(rootFinset K (T := S) (𝟙 S.toGrp ≫ i)) ≃ ↥(rootFinset K i)),
            C.IsLabelEquiv R c ∧ D.orbits.IsLabelEquiv R o ∧ D.weights.IsLabelEquiv R b ∧
            (∀ α, o (D.π α) = c α) ∧ (∀ O, b (D.r O) = o O) ∧ ∀ β, (b β).val = β.val) ∧
    IsTwistedLevi (𝟙 G) ∧ IsEmpty (LeviOrbitLimit K (𝟙 G)) ∧
    (∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ G) (hj : IsMaximalTorus j),
      leviComplement K (𝟙 G) j = ∅ ∧ leviOrbitSet K (𝟙 G) hj = ∅) ∧
    ∀ (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ G),
      IsLargestCentralSubtorus z → rootFinset K (z ≫ 𝟙 G) = ∅

end Langlands.Endoscopy.Cover
