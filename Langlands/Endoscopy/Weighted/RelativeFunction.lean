import Langlands.Endoscopy.Weighted.RelativeBlock
import Langlands.Endoscopy.SimultaneousTransfer.StableDiscriminant
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # The relative determinant on rational points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.Endoscopy.SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology Matrix
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Endoscopy.Weighted.RelativeBlock

universe u v
variable {F : Type u} [Field F]

private theorem continuous_compressed_det [TopologicalSpace F] [IsTopologicalRing F]
    {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (W : Submodule F V) (p : V →ₗ[F] W) {X : Type v} [TopologicalSpace X]
    (a : X → Module.End F V) (h : ∀ x (l : V →ₗ[F] F), Continuous fun y => l (a y x)) :
    Continuous fun y => (1 - p.comp ((a y).comp W.subtype)).det := by
  let b := Module.finBasis F W
  simp_rw [← LinearMap.det_toMatrix b]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  rw [show (fun y => LinearMap.toMatrix b b (1 - p.comp ((a y).comp W.subtype)) i j) =
      fun y => b.coord i (b j) - (b.coord i).comp p (a y (b j).val) by
    funext y
    simp only [LinearMap.toMatrix_apply, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, map_sub, Module.Basis.coord_apply, Finsupp.sub_apply]]
  exact continuous_const.sub (h _ _)

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Compress the twisted differential to the transverse subspace along the
zero weight space. The determinant is defined on the entire rational chart. -/
def relativeFunction (θ : G ≅ G) (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G)
    (y : rationalPoints G) : F :=
  let p := (transverse i).projectionOnto (weightSpace i 0) (complement hT i).symm
  (1 - p.comp ((adjointDifferential θ y).comp (transverse i).subtype)).det

theorem relativeFunction_eq_delta (θ : G ≅ G) (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G)
    (y : rationalPoints G) (hy : i ≫ (adjointAt θ y).hom = i) :
    relativeFunction θ hT i y = delta hy := by
  unfold relativeFunction delta
  dsimp only
  congr 2
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, adjointDifferential,
    LinearEquiv.coe_coe, ← action_apply hy, Submodule.projectionOnto_apply_left]

-- Use the adjoint representation in finite Lie coordinates as in StableDiscriminant.
theorem continuous_adjoint_entry [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsAffine G.X.left] (θ : G ≅ G)
    (x : Additive (lieKernel G F)) (l : Additive (lieKernel G F) →ₗ[F] F) :
    Continuous (fun y => l (adjointDifferential θ y x)) := by
  let c := Lie.finiteCoordinates G
  let e := Lie.coordinateEquiv c F
  let ρ := Lie.adjointRepresentation c
  let z := Lie.targetMapLinear θ.hom F x
  have h (y : rationalPoints G) : e (adjointDifferential θ y x) =
      (ρ.rationalMatrix y).val *ᵥ e z := by
    have he : G.constantPoint y (ringTest F F) = rationalPointEquiv F G.X y := by
      apply RingPoint.ext
      change (ringTest F F).hom ≫ y.left = (rationalPointEquiv F G.X y).left
      rw [rationalPointEquiv_left]
      change Spec.algebraMap F F ≫ y.left = y.left
      simp [Spec.algebraMap]
    rw [adjointDifferential, adjointAt, Iso.trans_hom, targetMapLinear_comp_apply,
      Lie.targetMapLinear_innerIso, JordanComponents.rationalMatrix_eq_affineMatrix, ← he]
    exact (Lie.adjointRepresentation_affineAction c (CommAlgCat.of F F)
      (G.constantPoint y (ringTest F F)) z).symm
  have hm : Continuous (fun y : rationalPoints G => (ρ.rationalMatrix y).val) :=
    continuous_matrix fun i j => ρ.continuous_rationalMatrix_entry i j
  have hl : Continuous (l.comp e.symm.toLinearMap) := IsModuleTopology.continuous_of_linearMap _
  convert hl.comp (hm.matrix_mulVec (continuous_const (y := e z))) using 1
  funext y
  simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h,
    LinearEquiv.symm_apply_apply]

theorem continuous_relativeFunction [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsAffine G.X.left] (θ : G ≅ G)
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) : Continuous (relativeFunction θ hT i) :=
  continuous_compressed_det (F := F) (V := Additive (lieKernel G F)) (transverse i)
    ((transverse i).projectionOnto (weightSpace i 0) (complement hT i).symm)
    (adjointDifferential θ) (continuous_adjoint_entry θ)

variable (θ : G ≅ G) (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

theorem equisingular_iff_relativeFunction [CharZero F] (y : rationalPoints G)
    (hy : χ ≫ (adjointAt θ y).hom = χ) :
    Equisingular (Dynamic.centralizer χ) (adjointAt θ y) ↔
      relativeFunction θ isSplitTorus_gm χ y ≠ 0 := by
  rw [← torusCentralizer_gm_eq_dynamicCentralizer, relativeFunction_eq_delta θ _ χ y hy]
  exact equisingular_iff isSplitTorus_gm hy

theorem relativeFunction_conj (g y : rationalPoints G)
    (hg : g ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
    (hy : χ ≫ (adjointAt θ y).hom = χ) :
    relativeFunction θ isSplitTorus_gm χ ((rationalTwist θ).conj g y) =
      relativeFunction θ isSplitTorus_gm χ y := by
  have he := Dynamic.comp_innerIso_hom_eq_of_mem_centralizer χ hg
  have h : χ ≫ (adjointAt θ ((rationalTwist θ).conj g y)).hom = χ := by
    apply (cancel_mono (G.innerIso g).hom).mp
    rw [Category.assoc, adjointAt_conj, ← Category.assoc, he, hy]
  rw [relativeFunction_eq_delta θ _ χ _ h, relativeFunction_eq_delta θ _ χ _ hy]
  exact delta_eq_of_intertwine h hy (G.innerIso g) he (adjointAt_conj θ g y)

end Langlands.Endoscopy.Weighted.RelativeBlock
