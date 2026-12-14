import Langlands.Geometry.FormalGroup.FiniteDieudonnePointScheme

/-! # The essential image of the primitive covector functor -/

noncomputable section

set_option maxHeartbeats 600000

namespace Langlands.FiniteDieudonneModule
open _root_.AlgebraicGeometry

open WittCovector DieudonneCovectors GroupScheme.AffineCoordinates

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (T : FinitePGroupScheme p k) {B : Type u} [CommRing B] [Algebra k B] [CharP B p]

attribute [local instance] coordinateCharP

local notation "A" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "D" => finiteModule p k T

/-- Evaluation on primitive covectors as a point of the associated finite module. -/
def evalPoint (a : A →ₐ[k] B) : (D).points B :=
  ⟨pointEvaluation p k T a,pointEvaluation_frobenius p k T a,pointEvaluation_verschiebung p k T a⟩

theorem evalPoint_bijective (h : HasAffinePointReconstruction p k T) :
    Function.Bijective (evalPoint (B := B) T) := by
  constructor
  · intro a b he
    apply pointEvaluation_ext p k T h
    intro x
    exact congrArg (fun g : (D).points B => g.val x) he
  · intro g
    obtain ⟨a,ha,_⟩ := h B g.val g.property.1 g.property.2
    exact ⟨a,Subtype.ext (LinearMap.ext ha)⟩

variable (M : FiniteDieudonneModule p k)

private local instance pointBi : Bialgebra k M.PointRing := M.pointBialgebra

variable (e : M.PointRing ≃ₐc[k] hopfAlgebra T.G.toGrp)

/-- Transport the primitive universal covectors through a coordinate identification. -/
def universalHom : M.Hom (D) := by
  let u := M.mapPoint (C := A) e.toAlgEquiv.toAlgHom M.universalPoint
  have hu (x : M.X) : u.val x ∈ primitives p k A :=
    (DieudonneCovectors.map p k e.toBialgHom ⟨_, M.universal_primitive x⟩).property
  exact ⟨u.val.codRestrict _ hu,fun x => Subtype.ext (u.property.1 x),
    fun x => Subtype.ext (u.property.2 x)⟩

theorem precompose_evalPoint (a : A →ₐ[k] B) :
    precompose (universalHom T M e) (evalPoint T a) =
      M.pointEquiv (a.comp e.toAlgEquiv.toAlgHom) := by
  apply entry_ext
  intro x
  rfl

theorem precompose_universal_bijective (h : HasAffinePointReconstruction p k T) :
    Function.Bijective (precompose (B := B) (universalHom T M e)) := by
  have hev := evalPoint_bijective (B := B) T h
  constructor
  · intro g g' he
    obtain ⟨a,rfl⟩ := hev.2 g
    obtain ⟨b,rfl⟩ := hev.2 g'
    rw [precompose_evalPoint, precompose_evalPoint] at he
    have he' := (M.pointEquiv (B := B)).injective he
    congr 1
    apply AlgHom.ext
    intro x
    obtain ⟨y,rfl⟩ := e.toAlgEquiv.surjective x
    exact DFunLike.congr_fun he' y
  · intro g
    obtain ⟨a,rfl⟩ := (M.pointEquiv (B := B)).surjective g
    refine ⟨evalPoint T (a.comp e.toAlgEquiv.symm.toAlgHom),?_⟩
    rw [precompose_evalPoint]
    apply congrArg
    ext x
    exact congrArg a (e.toAlgEquiv.symm_apply_apply x)

theorem universalHom_bijective (h : HasAffinePointReconstruction p k T) :
    Function.Bijective (universalHom T M e).val := by
  have hb := precompose_universal_bijective (B := CartierSeries.C p k) T M e h
  exact ⟨injective_of_precompose_surjective _ hb.2,surjective_of_precompose_injective _ hb.1⟩

/-- Every finite Dieudonné module occurs as the primitive covectors of a finite
commutative group of p-power exponent, assuming affine point reconstruction. -/
theorem essentiallySurjective (h : PrimitiveAffinePointReconstructionStatement p k) :
    ∃ U : FinitePGroupScheme p k, (finiteModule p k U).Isomorphic M := by
  let f := universalHom M.pointScheme M M.pointCoordinates
  let d := LinearEquiv.ofBijective f.val
    (universalHom_bijective M.pointScheme M M.pointCoordinates (h M.pointScheme))
  refine ⟨M.pointScheme,d.symm,fun x => ?_,fun x => ?_⟩
  · apply d.injective
    change d (d.symm _) = f.val (M.F (d.symm x))
    rw [d.apply_symm_apply, f.property.1, show f.val (d.symm x) = x from d.apply_symm_apply x]
  · apply d.injective
    change d (d.symm _) = f.val (M.V (d.symm x))
    rw [d.apply_symm_apply, f.property.2, show f.val (d.symm x) = x from d.apply_symm_apply x]

end Langlands.FiniteDieudonneModule
