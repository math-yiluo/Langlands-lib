import Langlands.Stabilization.Geometric.UnipotentParabolicMeasure
import Langlands.Stabilization.Geometric.UnipotentRadicalCells
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Algebraic radical parameters and the subgroup in the height domain -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory Langlands.GroupScheme
open Langlands.Global Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {V : Finset (Place F)} {U : GroupScheme (Spec (CommRingCat.of F))}

namespace GlobalKGroup

/-- The homomorphism on coefficient points used in a radical translate. -/
def coefficientHom (G : GlobalKGroup F) (V : Finset (Place F))
    (i : G.Index) (j : U ⟶ (G.component i).G) :
    (∀ v : V, U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) →*
      G.ComponentPoints V (G.indices V i) where
  toFun := G.coefficientImage V i j
  map_one' := by funext v; simp [coefficientImage]
  map_mul' a b := by funext v; simp only [coefficientImage, Pi.mul_apply, map_mul]

private theorem local_closed {v : Place F} {C : Component F} {D : Component (AtPlace F v)}
    (l : ComponentLocalization C D) [IsAffine U.X.left] (j : U ⟶ C.G)
    [IsClosedImmersion j.hom.hom.left] :
    letI := U.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v))
    IsClosedEmbedding (fun a => rationalPoints.map l.iso.hom
      ((baseChangeCoeffEquiv F (AtPlace F v) C.G).symm
        (U.affinePointsTarget j (CommAlgCat.of F (AtPlace F v)) a))) := by
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := D.reductive.isAffineHom
  let := isAffine_of_isAffineHom D.G.X.hom
  let := U.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v))
  have : IsAffine (baseChanged F (AtPlace F v) C.G).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback C.G.X.hom (baseMap F (AtPlace F v)))
    infer_instance
  let : TopologicalSpace (rationalPoints (baseChanged F (AtPlace F v) C.G)) :=
    rationalPointTopology (AtPlace F v) (baseChanged F (AtPlace F v) C.G).X
  have : IsIso l.iso.hom.hom.hom.left := Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) l.iso.hom
  have hl : IsClosedEmbedding (rationalPoints.map l.iso.hom) :=
    isClosedEmbedding_rationalPointMap (AtPlace F v) l.iso.hom.hom.hom
  let := C.G.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v))
  exact hl.comp ((baseChangeCoeffContinuousMulEquiv F (AtPlace F v) C.G).symm.toHomeomorph.isClosedEmbedding.comp
    (GroupScheme.isClosedEmbedding_affinePointsTarget _ _ _ j))

theorem closed_coefficientHom (G : GlobalKGroup F) (V : Finset (Place F))
    (i : G.Index) [IsAffine U.X.left] (j : U ⟶ (G.component i).G)
    [IsClosedImmersion j.hom.hom.left] :
    letI (v : ↥V) : TopologicalSpace (U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
      U.affinePointsTopologicalSpace _
    IsClosedEmbedding (G.coefficientHom V i j) := by
  let (v : ↥V) : TopologicalSpace (U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
    U.affinePointsTopologicalSpace _
  exact IsClosedEmbedding.piMap fun v : V => local_closed ((G.localization v.val).component i) j

end GlobalKGroup

namespace LeviInduction.Parabolic

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact domainMeasurable domainBorel

variable {A : CoefficientCase.{u,v,w,r} F} {I : LeviInduction A} {H : Type u}
    {Q : UnipotentSeries I.M.D H} {y : H} (C : I.Parabolic Q y)

/-- The subgroup used in the integral is exactly the image of the product
of points of the geometric unipotent radical of this rational parabolic. -/
structure RadicalModel where
  P : GroupScheme (Spec (CommRingCat.of F))
  U : GroupScheme (Spec (CommRingCat.of F))
  p : P ⟶ (A.G.component (I.targetIndex Q.P y)).G
  l : (I.M.G.component (Q.P.rep y).i).G ⟶ P
  j : U ⟶ P
  parabolic : IsParabolicSubgroup p
  levi : IsRationalLeviSubgroup l
  comp : l ≫ p = I.embedding.map (Q.P.rep y).i
  radical : LeviSubgroup.IsGeometricUnipotentRadical j
  image : Set.range (A.G.coefficientImage A.V (I.targetIndex Q.P y) (j ≫ p)) =
    Set.range (fun a : C.D.U => a.val.val)

namespace RadicalModel

variable {C} (R : C.RadicalModel)

abbrev Parameters := ∀ v : A.V, R.U.affinePoints (CommAlgCat.of F (AtPlace F v.val))

local instance parameterTopology (v : ↥A.V) :
    TopologicalSpace (R.U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
  R.U.affinePointsTopologicalSpace _

abbrev coordinates := A.G.coefficientHom A.V (I.targetIndex Q.P y) (R.j ≫ R.p)

theorem closed_coordinates : IsClosedEmbedding R.coordinates := by
  have : IsAffineHom R.P.X.hom := R.levi.isAffineHom
  have : IsClosedImmersion R.j.hom.hom.left := R.radical.1.isClosedSubgroup
  have : IsClosedImmersion R.p.hom.hom.left := R.parabolic.isClosedSubgroup
  have : IsAffineHom R.U.X.hom := by
    have ha : IsAffineHom (R.j.hom.hom.left ≫ R.P.X.hom) := inferInstance
    simpa only [Over.w] using ha
  have : IsAffine R.U.X.left := isAffine_of_isAffineHom R.U.X.hom
  have : IsClosedImmersion (R.j ≫ R.p).hom.hom.left := by
    change IsClosedImmersion (R.j.hom.hom.left ≫ R.p.hom.hom.left)
    infer_instance
  exact A.G.closed_coefficientHom A.V _ _

theorem parameter_exists : ∀ a : C.D.U, ∃ z : R.Parameters, R.coordinates z = a.val.val := by
  intro a
  change a.val.val ∈ Set.range (A.G.coefficientImage A.V _ (R.j ≫ R.p))
  rw [R.image]
  exact ⟨a,rfl⟩

/-- Use the algebraic parameter of an element of the topological subgroup. -/
def parameter : C.D.U →* R.Parameters where
  toFun a := (R.parameter_exists a).choose
  map_one' := R.closed_coordinates.injective (by rw [(R.parameter_exists 1).choose_spec, map_one]; rfl)
  map_mul' a b := R.closed_coordinates.injective (by
    rw [(R.parameter_exists (a*b)).choose_spec, map_mul, (R.parameter_exists a).choose_spec,
      (R.parameter_exists b).choose_spec]; rfl)

theorem parameter_eq (a : C.D.U) : R.coordinates (R.parameter a) = a.val.val :=
  (R.parameter_exists a).choose_spec

theorem parameter_surjective : Function.Surjective R.parameter := by
  intro z
  have hz : R.coordinates z ∈ Set.range (fun a : C.D.U => a.val.val) := by
    rw [← R.image]; exact ⟨z,rfl⟩
  obtain ⟨a,ha⟩ := hz
  exact ⟨a,R.closed_coordinates.injective ((R.parameter_eq a).trans ha)⟩

theorem parameter_embedding : IsEmbedding R.parameter := by
  have h : IsEmbedding (R.coordinates ∘ R.parameter) := by
    rw [show R.coordinates ∘ R.parameter = (fun a : C.D.U => a.val.val) from funext R.parameter_eq]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact R.closed_coordinates.isEmbedding.of_comp_iff.mp h

open Langlands.TraceFormula Ordinary.RationalTest MeasureTheory.Measure
attribute [local instance] component_group OrbitalLift.place_secondCountable
  OrbitalLift.component_secondCountable

include R in
/-- Almost every element of the actual radical subgroup translates the
source point into a class with open radical intersection. -/
theorem ae_cells (h : UnipotentRadicalCellsStatement.{u})
    (reps : A.G.UnipotentRepresentatives A.V) :
    ∀ᵐ a : C.D.U ∂C.D.du, (C.e (Q.P.rep y).heightPoint).val * a.val ∈ I.cells Q y := by
  let := borel R.Parameters
  have : BorelSpace R.Parameters := ⟨rfl⟩
  have : IsTopologicalGroup R.Parameters :=
    R.closed_coordinates.isEmbedding.isInducing.isTopologicalGroup R.coordinates
  have : SecondCountableTopology R.Parameters :=
    R.closed_coordinates.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace C.D.U := C.D.compactU
  have : SecondCountableTopology C.D.U := IsEmbedding.subtypeVal.secondCountableTopology
  have : C.D.du.IsHaarMeasure := C.D.haarU
  have hclosed : IsClosedEmbedding R.parameter :=
    ⟨R.parameter_embedding,by rw [Set.range_eq_univ.mpr R.parameter_surjective]; exact isClosed_univ⟩
  have hm := hclosed.measurableEmbedding
  have : SigmaFinite (C.D.du.map R.parameter) := hm.sigmaFinite_map
  have : IsMulLeftInvariant (C.D.du.map R.parameter) :=
    isMulLeftInvariant_map R.parameter.toMulHom hm.measurable R.parameter_surjective
  have hu := ((Q.P.rep y).normalize_outside (Q.good _) (Q.P.unip y)).1
  have H := h I.embedding A.V A.Z _ _ A.T.arch hu R.P R.U R.p R.l R.j R.parabolic
    R.levi R.comp R.radical
  obtain ⟨s,hs,ha⟩ := H.2 reps (C.D.du.map R.parameter)
  filter_upwards [ae_of_ae_map hm.measurable.aemeasurable ha] with a ha'
  obtain ⟨b,hb,g,hg⟩ := ha'
  have hh : IsConj b ((C.e (Q.P.rep y).heightPoint).val * a.val) := by
    refine isConj_iff.mpr ⟨g,Subtype.ext ?_⟩
    change MulAut.conj g.val b.val = (C.e (Q.P.rep y).heightPoint).val.val * a.val.val
    rw [C.point, ← R.parameter_eq a]
    exact hg
  exact (I.cells_conj Q y hh).mp (hs b hb)

end RadicalModel
end LeviInduction.Parabolic
end Langlands.Stabilization.Geometric
