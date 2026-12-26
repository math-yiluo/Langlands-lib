import Langlands.Endoscopy.Weighted.FacetChamberPositivity
import Langlands.Endoscopy.Weighted.FacetRadicalForm

/-! # The chamber dictionary from the rational parabolics of the faces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open scoped CategoryTheory.MonObj ValuativeRel RealInnerProductSpace

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

namespace Inherited

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {t : Transport R k} {v₀ : ToralPoint D ℚ} {I : Set D.I} {W : Words I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- The radical forms of the chamber parabolics decrease across every wall. -/
theorem formLtAcrossWalls (Y : Inherited t S W v₀ e P) : Y.FormLtAcrossWalls :=
  fun hv Z Z' => RadicalModel.form_lt hv Z Z'

end Inherited

/-- **The chamber dictionary from the rational parabolics of the faces**: the statement that
`FaceParabolicStatement` implies `FaceChamberStatement`. -/
def FaceChamberOfParabolicStatement : Prop :=
  FaceParabolicStatement.{i,x,y,r,u,w} → FaceChamberStatement.{i,x,y,r,u,w}

/-- **Chamber dictionary, positivity and face data** (Arthur 1981, §§1–2), from the rational
parabolics of the faces. -/
theorem faceChamberStatement_of_faceParabolic (h3 : FaceParabolicStatement.{i,x,y,r,u,w}) :
    FaceChamberStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ N hN hX he hv₀ Y
  exact ⟨Y.chamberEquiv,
    fun g => Y.isPositiveOrthogonalSet_of_form_lt h3 hN hX he hv₀ Y.formLtAcrossWalls g,
    fun J => Y.faceData_chamberEquiv he J⟩

/-- `FaceParabolicStatement` implies `FaceChamberStatement`. -/
theorem faceChamberOfParabolicStatement : FaceChamberOfParabolicStatement.{i,x,y,r,u,w} :=
  faceChamberStatement_of_faceParabolic

/-- **Reduction of the relative splitting** to the splitting at zero, the root set of the root
vectors and the rational parabolics of the faces: `faceSplitting_of_pieces` with the chamber
dictionary supplied by `faceChamberStatement_of_faceParabolic`. -/
theorem faceSplitting_of_faceParabolic (h0 : SplittingAtZeroStatement.{w})
    (h1 : RootSetStatement.{i,x,y,r,u,w})
    (h3 : FaceParabolicStatement.{i,x,y,r,u,w}) (h3' : FaceParabolicStatement.{i,x,y,r,u',w}) :
    FaceSplittingStatement.{i,x,y,r,u,u',w} :=
  faceSplitting_of_pieces h0 h1 (faceChamberStatement_of_faceParabolic h3)
    (faceChamberStatement_of_faceParabolic h3') h3 h3'

end Langlands.Endoscopy.Weighted.Facet
