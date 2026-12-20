import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionFixes
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionSemisimple
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionDifferential
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionTorus

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme

universe u

/-- At a twisted semisimple point of a geometrically inner automorphism of a connected
reductive group, `1 - adjointDifferential φ P` has no nontrivial Jordan block for the
eigenvalue zero. -/
theorem sub_adjointDifferential_of_twistedSemisimple {F : Type u} [Field F]
    {J : GroupScheme (Spec (CommRingCat.of F))} (hJ : IsConnectedReductive J)
    [IsAffineHom J.X.hom] {φ : J ≅ J} (hφ : GeometricallyInner φ) {P : rationalPoints J}
    (hP : TwistedSemisimple φ P) (X : Additive (lieKernel J F))
    (h : (LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F)))
      ((LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F))) X) = 0) :
    (LinearMap.id - adjointDifferential φ P : Module.End F (Additive (lieKernel J F))) X = 0 := by
  obtain ⟨t, ht⟩ := hφ
  obtain ⟨B, T, i, j, hij, e, d, hi, hj⟩ := hP
  have hσ : (GroupScheme.baseChange (toAlgebraicClosure F)).map (adjointAt φ P).hom =
      (((GroupScheme.baseChange (toAlgebraicClosure F)).obj J).innerIso
        (baseChangeBasePoint (toAlgebraicClosure F) J P * t)).hom := by
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, ← Functor.mapIso_hom, ht,
      baseChange_innerIso_hom, innerIso_mul_hom]
  rw [Functor.mapIso_hom, hσ] at hi hj
  obtain ⟨t₀, ht₀⟩ :=
    mem_torus_of_preserves_borelPair hJ.baseChange_toAlgebraicClosure hij _ e d hi hj
  rw [ht₀] at hσ
  exact sub_adjointDifferential_of_torusPoint hJ φ P j hij.2.1 t₀ hσ X h

/-- **MW I.4.11(i).** For an auxiliary central extension and a strongly regular point `p`
upstairs, the projected point carries a smooth affine model of its twisted centralizer whose
neutral rational points centralize the projected point, and every rational lift of such a
neutral point fixes `p`. -/
theorem auxiliaryProjection : AuxiliaryProjectionStatement.{u} := by
  intro F _ _ H J θ φ E p
  have hJ := E.upstairs.isConnectedReductive
  have hH := E.downstairs.isConnectedReductive
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : Smooth H.X.hom := hH.smooth
  obtain ⟨Z, hZs, hZa, i, hrep, -⟩ :=
    exists_smooth_fixedModel H (adjointAt θ (E.project p.val)).hom
  have hss := p.property.some.semisimple
  exact ⟨{ semisimple := twistedSemisimple_project E p.val hss
           Z := Z
           smooth := hZs
           affine := hZa
           i := i
           represents := hrep
           le := (schemeCentralizer H θ (E.project p.val) Z i hrep).2.1
           fixes := Auxiliary.fixes_of_semisimple E p.val
             (sub_adjointDifferential_of_twistedSemisimple hJ E.innerUp hss) Z i hrep }⟩

end Langlands.Endoscopy.SimultaneousTransfer
