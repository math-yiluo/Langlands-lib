import Langlands.Endoscopy.Weighted.GeometricDiscPoints
import Langlands.Endoscopy.Weighted.GeometricBranches
import Langlands.Ngo.Nonstandard.MarkedDiscExtension

/-! # Geometric coordinates from coordinate discs over closed residue fields -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct Langlands.Ngo.Hitchin.KernelGluing
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace Langlands.Endoscopy.Weighted.CurveFrame
variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  (δ : ∀ x : Places X, Coordinate X x.val) (x : Places X) (φ : Embeddings X x)
local notation "Ω₀" => AlgebraicClosure k
local notation "t₀" => fieldMap (k := k) Ω₀
local notation "Y₀" => geometricCurve X
local notation "p₀" => residuePoint X x φ

/-- Extension of the coordinate disc to a given geometric embedding. -/
def residueDisc : FormalDisc X t₀ := by
  letI := scalars X x.val
  exact Nonstandard.MarkedDisc.extend (δ x).disc φ.toRingHom (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes)))

theorem residueDisc_point : (residueDisc X δ x φ).point = (p₀).left := by
  unfold residueDisc
  rw [Nonstandard.MarkedDisc.point_extend, (δ x).centre]
  rfl

variable [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
private local instance smoothBase : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
private local instance smoothGeom : SmoothOfRelativeDimension 1 (geometricCurve X).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst t₀ X.hom))

/-- A coordinate on the geometric curve at each point over the given place. -/
def residueCoordinate (b : Σ x, Embeddings X x) : Coordinate Y₀ (geometricPlaces X b).val :=
  coordinate X t₀ (residuePoint X b.1 b.2) (residueDisc X δ b.1 b.2)
    (residueDisc_point X δ b.1 b.2)

private theorem extendAlong {I Z : Type*} {p : Z → Prop} (e : I ≃ Subtype p)
    (C : Z → Type*) (h : ∀ z, Nonempty (C z)) (c : ∀ i, C (e i).val) :
    ∃ g : ∀ z, C z, ∀ i, g (e i).val = c i := by
  refine ⟨fun z => if hz : p z then Equiv.piCongrLeft (fun y => C y.val) e c ⟨z,hz⟩
    else (h z).some, fun i => ?_⟩
  dsimp only
  rw [dite_eq_left (e i).property]
  exact Equiv.piCongrLeft_apply_apply (fun y => C y.val) e c i

private theorem coordinates_exist :
    ∃ g : ∀ y : geom X, Coordinate Y₀ y,
      ∀ b, g (geometricPlaces X b).val = residueCoordinate X δ b :=
  extendAlong (geometricPlaces X) (Coordinate Y₀) (fun y => coordinate_nonempty Y₀ y)
    (residueCoordinate X δ)

/-- Coordinates on all points, using an arbitrary smooth coordinate at nonclosed points. -/
def geometricCoordinates : ∀ y : geom X, Coordinate Y₀ y :=
  (coordinates_exist X δ).choose

theorem geometricCoordinates_apply (b : Σ x, Embeddings X x) :
    geometricCoordinates X δ (geometricPlaces X b).val = residueCoordinate X δ b :=
  (coordinates_exist X δ).choose_spec b

variable {n : Places X → ℕ} (e : ∀ x, Fin (n x + 1) ≃ Embeddings X x)

/-- Convert an ordering of each residue embedding set to an ordering of geometric points. -/
def branchEnumeration : LangSubgroup.Branch n ≃ BranchSplitting.Closed (geom X) :=
  (Equiv.sigmaCongrRight e).trans (geometricPlaces X)

theorem branchEnumeration_apply (i : Fin (n x + 1)) :
    branchEnumeration X e ⟨x,i⟩ = geometricPlaces X ⟨x,e x i⟩ := rfl

end Langlands.Endoscopy.Weighted.CurveFrame
