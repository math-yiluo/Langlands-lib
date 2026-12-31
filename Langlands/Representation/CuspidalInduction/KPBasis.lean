import Langlands.Representation.CuspidalInduction.KPDepth
import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Langlands.GroupScheme.Torus.LatticeGalois

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
open Filter Topology

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

theorem lattice_basis :
    ∃ I : Type u, Finite I ∧ Nonempty (Module.Basis I ℤ (cocharacterLattice P.S)) := by
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  let I := hS.choose
  let _ : Finite I := hS.choose_spec.choose
  let _ : Fintype I := Fintype.ofFinite I
  let e₀ : P.S.toGrp ≅ (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I).toGrp :=
    hS.choose_spec.choose_spec.some
  let e : P.S ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I :=
    { hom := Additive.ofMul e₀.hom
      inv := Additive.ofMul e₀.inv
      hom_inv_id := congrArg Additive.ofMul e₀.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e₀.inv_hom_id }
  let l : cocharacterLattice P.S ≃ₗ[ℤ] (I → ℤ) :=
    ((cocharacterLattice.congr e).trans (splitTorus.cocharacterLatticeEquiv F I)).toIntLinearEquiv
  exact ⟨I,inferInstance,⟨(Pi.basisFun ℤ I).map l.symm⟩⟩

theorem relative_roots_finite : Finite (relativeRoots P.i) :=
  by
    let _ : Smooth G.X.hom := P.isConnectedReductive.smooth
    exact (P.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots P.i).to_subtype

end CuspidalInduction
