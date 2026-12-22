import Langlands.Stabilization.Elliptic.SL2.Measures
import Langlands.Stabilization.Elliptic.SL2.AdelicTraceProof

/-! # Transporters for points of the adelic locus of a regular elliptic class of SL₂ -/

noncomputable section

open scoped MatrixGroups CategoryTheory.MonObj
open Langlands.Endoscopy.EllipticSL2 Langlands.Global Langlands.GroupScheme

set_option autoImplicit false

namespace Langlands.Stabilization.Elliptic.SL2

section Coordinates

variable {F : Type} [Field F]

/-- Matrix coordinates of affine points of `SL₂` are natural in the test algebra. -/
theorem coordinates_affinePointMap {A B : Type} [CommRing A] [Algebra F A] [CommRing B]
    [Algebra F B] (f : A →ₐ[F] B) (y : (group F).affinePoints (CommAlgCat.of F A)) :
    coordinates F B ((group F).affinePointMap (CommAlgCat.ofHom f) y) =
      Matrix.SpecialLinearGroup.map f.toRingHom (coordinates F A y) := by
  have h := Corepresented.affinePointsEquiv_naturality
    (SpecialLinear.functor (Fin 2) (CommRingCat.of F))
    (SpecialLinear.corepresentableBy (Fin 2) (CommRingCat.of F)) (CommAlgCat.ofHom f) y
  rw [affinePointMap_apply]
  exact h

theorem map_map_specialLinear {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (M : SL(2, R)) :
    Matrix.SpecialLinearGroup.map g (Matrix.SpecialLinearGroup.map f M) =
      Matrix.SpecialLinearGroup.map (g.comp f) M :=
  rfl

end Coordinates

variable {F : Type} [Field F] [NumberField F]

/-- A point of the adelic locus over the geometric class of a regular torus point is
conjugate to the diagonal image of that point by an invertible adelic matrix. -/
theorem exists_transports_of_mem_adelicLocus {p : ∀ E : Quadratics F, Presentation E}
    (I : TraceIndex p) (E : Quadratics F) (z : RegularPoints (p E).d)
    (x : AdelicGroupPoints F (group F))
    (hx : x ∈ adelicLocus F (group F) (I.cl (I.tr ⟨E, z⟩))) :
    ∃ g, Transports (Matrix.SpecialLinearGroup.map (Global.diagonal F) (embed (p E).d z.val))
      (coordinates F (Adeles F) x) g := by
  let : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  have hA := adelicTrace.{0} F (p E).d z.val z.property
  rw [I.cl_spec] at hx
  have hc : IsConj
      ((group F).affinePointMap (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)) x)
      ((group F).affinePointMap (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] GeometricAdeles F))
        ((coordinates F (AlgebraicClosure F)).symm
          (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F))
            (embed (p E).d z.val)))) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp hx
  have h1 : (Algebra.TensorProduct.includeRight :
      AlgebraicClosure F →ₐ[F] GeometricAdeles F).toRingHom.comp
        (algebraMap F (AlgebraicClosure F)) =
      (algebraMap (Adeles F) (GeometricAdeles F)).comp (Global.diagonal F) :=
    RingHom.ext fun a => (AlgHom.commutes (Algebra.TensorProduct.includeRight :
      AlgebraicClosure F →ₐ[F] GeometricAdeles F) a).trans
      (IsScalarTower.algebraMap_apply F (Adeles F) (GeometricAdeles F) a)
  have h2 : (Algebra.TensorProduct.includeLeft :
      Adeles F →ₐ[F] GeometricAdeles F).toRingHom =
      algebraMap (Adeles F) (GeometricAdeles F) := by
    ext a
    simp [Algebra.TensorProduct.algebraMap_apply]
  have e1 : coordinates F (GeometricAdeles F) ((group F).affinePointMap (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)) x) =
      Matrix.SpecialLinearGroup.map (algebraMap (Adeles F) (GeometricAdeles F))
        (coordinates F (Adeles F) x) :=
    (coordinates_affinePointMap _ x).trans (by rw [h2])
  have e2 : coordinates F (GeometricAdeles F) ((group F).affinePointMap (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] GeometricAdeles F))
        ((coordinates F (AlgebraicClosure F)).symm
          (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F))
            (embed (p E).d z.val)))) =
      Matrix.SpecialLinearGroup.map (algebraMap (Adeles F) (GeometricAdeles F))
        (Matrix.SpecialLinearGroup.map (Global.diagonal F) (embed (p E).d z.val)) :=
    (coordinates_affinePointMap _ _).trans (by
      rw [MulEquiv.apply_symm_apply, map_map_specialLinear, map_map_specialLinear, h1])
  have hc' : IsConj
      (Matrix.SpecialLinearGroup.map (algebraMap (Adeles F) (GeometricAdeles F))
        (Matrix.SpecialLinearGroup.map (Global.diagonal F) (embed (p E).d z.val)))
      (Matrix.SpecialLinearGroup.map (algebraMap (Adeles F) (GeometricAdeles F))
        (coordinates F (Adeles F) x)) := by
    rw [← e1, ← e2]
    exact (MonoidHom.map_isConj (coordinates F (GeometricAdeles F)).toMonoidHom hc).symm
  exact (hA.2.1 _).mp ((hA.1 _).mp hc')

end Langlands.Stabilization.Elliptic.SL2
