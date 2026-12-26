import Langlands.Stabilization.Geometric.UnipotentCellIntegrals
import Langlands.Stabilization.Geometric.Descent.IntegralLevels
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Analysis.Local.NormalSubgroupModularCharacter
import Langlands.Analysis.Local.ProductModularCharacter
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction
import Langlands.Global.LocalModularCharacterAdjointDeterminantProof
import Langlands.GroupScheme.Lie.AdjointDeterminantReductiveProof
import Langlands.GroupScheme.Rational.CharacterLine

/-! # Haar measures on the central height groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open Langlands.Aubert.General Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj Classical NNReal

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact GeometricTests.partTopology
  OrbitalLift.place_locallyCompact OrbitalLift.place_secondCountable OrbitalLift.component_secondCountable
  GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

/-- Multiplicative homeomorphism to points of the original scheme over the completion. -/
def ComponentLocalization.placeHomeomorph {v : Place F} {C : Component F}
    {D : Component (AtPlace F v)} (l : ComponentLocalization C D) :
    D.points ≃ₜ* PlaceGroupPoints F C.G v where
  toFun := l.toPlacePoints
  invFun := l.fromPlacePoints
  map_mul' := map_mul _
  left_inv := l.fromPlacePoints_toPlacePoints
  right_inv := l.toPlacePoints_fromPlacePoints
  continuous_toFun := l.continuous_toPlacePoints
  continuous_invFun := l.continuous_fromPlacePoints

namespace HeightHaar

open AdelicGroupPoints

theorem place_modular (X : GroupScheme (Spec (CommRingCat.of F))) [IsAffine X.X.left]
    [LocallyOfFiniteType X.X.hom] (hs : Smooth X.X.hom)
    (h : Lie.adjointDeterminantCharacter X = 0) (v : Place F) (a : PlaceGroupPoints F X v) :
    modularCharacter a = 1 := by
  rw [PlaceGroupPoints.localModularCharacterAdjointDeterminant F X hs v a, h]
  change (placeNorm F v (characterUnits F X (0 : rationalCharacters X).toMul
    (placeCompletion F v) a) : ℝ≥0) = 1
  rw [characterUnits_zero, map_one, Units.val_one]

theorem place_unipotent (X : GroupScheme (Spec (CommRingCat.of F))) [IsAffine X.X.left]
    [LocallyOfFiniteType X.X.hom] (hs : Smooth X.X.hom) (hu : IsUnipotent X)
    (v : Place F) (a : PlaceGroupPoints F X v) : modularCharacter a = 1 := by
  apply place_modular X hs _ v a
  have e := hu.characterEval_eq_one (Lie.adjointDeterminantCharacter X) X.X (𝟙 _)
  rw [← characterEval_zero (G := X) X.X (𝟙 _)] at e
  simp only [characterEval_apply, Category.id_comp, EmbeddingLike.apply_eq_iff_eq] at e
  exact Additive.toMul.injective (Grp.hom_ext _ _ e)

theorem component_modular {v : Place F} {C : Component F} {D : Component (AtPlace F v)}
    (l : ComponentLocalization C D) (x : D.points) : modularCharacter x = 1 := by
  rw [← modularCharacter_continuousMulEquiv l.placeHomeomorph]
  exact place_modular C.G C.reductive.smooth
    (Lie.connectedReductiveAdjointDeterminant F C.G C.reductive) v _

theorem product_modular (G : GlobalKGroup F) (V : Finset (Place F)) (j : G.Indices V)
    (x : G.ComponentPoints V j) : modularCharacter x = 1 := by
  obtain ⟨i,rfl⟩ := G.onto V j
  rw [ProductMeasure.modularCharacter_pi]
  exact Finset.prod_eq_one fun v _ => component_modular ((G.localization v.val).component i) (x v)

theorem closed_normal {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] (D : Subgroup H) [D.Normal]
    (hc : IsClosed (D : Set H)) (h : ∀ x : H, modularCharacter x = 1) (x : D) :
    have : LocallyCompactSpace D := hc.locallyCompactSpace
    modularCharacter x = 1 := by
  let _ : MeasurableSpace H := borel _
  let _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (LeftQuotient D) := borel _
  let _ : BorelSpace (LeftQuotient D) := ⟨rfl⟩
  let _ : MeasurableSpace (H ⧸ D) := borel _
  let _ : BorelSpace (H ⧸ D) := ⟨rfl⟩
  exact (modularCharacter_normalSubgroup D hc x).trans (h x.val)

end HeightHaar

namespace GlobalCentralTorus

variable (Z : GlobalCentralTorus G) (V : Finset (Place F)) (j : G.Indices V)

theorem normal_domain : (Z.domain V j).Normal := by
  have core (i : G.Index) (k : G.Indices V) (e : G.indices V i = k) :
      (e ▸ Z.componentDomain V i : Subgroup (G.ComponentPoints V k)).Normal := by
    subst k
    unfold componentDomain
    infer_instance
  exact core _ _ (G.onto V j).choose_spec

theorem domain_modular (x : Z.domain V j) : modularCharacter x = 1 := by
  have := Z.normal_domain V j
  exact HeightHaar.closed_normal _ (OrbitalLift.closed_domain Z V j)
    (HeightHaar.product_modular G V j) x

theorem domain_right_invariant [MeasurableSpace (Z.domain V j)] [BorelSpace (Z.domain V j)]
    (dg : Measure (Z.domain V j)) [dg.IsHaarMeasure] : dg.IsMulRightInvariant :=
  ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one (Z.domain_modular V j) dg

end GlobalCentralTorus
end Langlands.Stabilization.Geometric
