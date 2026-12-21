import Langlands.Stabilization.Geometric.Descent.RationalClasses
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Torus.MultiplicativeTypeSemisimplePointsProof
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.JordanComponents.ClosedLift
import Langlands.GroupScheme.HomConjugacy
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality

/-! # Semisimple parts under conjugation and central translation -/

noncomputable section

universe u

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LinearAlgebra Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.Geometric

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [CharZero F]

namespace Component

variable {C D : Component F} {x s t : C.points}

/-- Evaluation of rational points as endomorphisms of the representation space. -/
def linearAction (C : Component F) {n : ℕ} (ρ : MatrixRepresentation C.G (Fin n)) :
    C.points →* Module.End F (Fin n → F) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp ρ.rationalMatrix)

theorem HasSemisimplePart.linearAction_eq (hx : C.HasSemisimplePart x s)
    {n : ℕ} (ρ : MatrixRepresentation C.G (Fin n)) :
    jordanSemisimplePart (C.linearAction ρ x) = C.linearAction ρ s := by
  obtain ⟨hs, y, hy, hc, rfl⟩ := hx
  let a := C.linearAction ρ
  have h₁ : (a s).IsSemisimple := ((C.semisimple_iff _).mp hs) n ρ
  have h₂ : IsNilpotent (a y - 1) := by
    change IsNilpotent (Matrix.toLinAlgEquiv' (ρ.rationalMatrix y : Matrix (Fin n) (Fin n) F) - 1)
    simpa only [map_sub, map_one] using (hy n ρ).map
      (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) F ≃ₐ[F] Module.End F (Fin n → F))
  have h₃ := (hc.map a).sub_right (Commute.one_right (a s))
  refine jordanSemisimplePart_eq_of_decomposition (a (s * y)) (a s * (a y - 1)) (a s)
    (h₃.isNilpotent_mul_left h₂) h₁ (Commute.mul_left rfl h₃.symm) ?_
  rw [map_mul, mul_sub, mul_one, sub_add_cancel]

theorem HasSemisimplePart.unique (hs : C.HasSemisimplePart x s)
    (ht : C.HasSemisimplePart x t) : s = t := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  obtain ⟨n, ρ, hρ⟩ := exists_mono_matrixRepresentation (G := C.G)
  apply ρ.rationalMatrix_injective
  apply Units.ext
  apply Matrix.toLinAlgEquiv'.injective
  exact (hs.linearAction_eq ρ).symm.trans (ht.linearAction_eq ρ)

theorem Semisimple.mul_of_commute (hs : C.Semisimple s) (ht : C.Semisimple t)
    (h : Commute s t) : C.Semisimple (s * t) := by
  apply (C.semisimple_iff _).mpr
  intro n ρ
  change (C.linearAction ρ (s * t)).IsSemisimple
  rw [map_mul]
  exact Module.End.IsSemisimple.mul_of_commute (h.map (C.linearAction ρ))
    (((C.semisimple_iff _).mp hs) n ρ) (((C.semisimple_iff _).mp ht) n ρ)

theorem Unipotent.map (hx : C.Unipotent x) (f : C.G ⟶ D.G) :
    D.Unipotent (rationalPoints.map f x) := by
  intro n ρ
  rw [rationalPoints.map_apply, ← MatrixRepresentation.rationalMatrix_restrict ρ f x]
  exact hx n (ρ.restrict f)

theorem HasSemisimplePart.map (hx : C.HasSemisimplePart x s) (f : C.G ⟶ D.G) :
    D.HasSemisimplePart (rationalPoints.map f x) (rationalPoints.map f s) := by
  obtain ⟨hs, y, hy, hc, rfl⟩ := hx
  exact ⟨hs.map f, _, hy.map f, hc.map _, map_mul _ _ _⟩

theorem HasSemisimplePart.conj (hx : C.HasSemisimplePart x s) (g : C.points) :
    C.HasSemisimplePart (MulAut.conj g x) (MulAut.conj g s) := by
  have h := hx.map (D := C) (C.G.innerIso g).hom
  simpa only [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self,
    MulAut.conj_apply] using h

theorem HasSemisimplePart.mul_central (hx : C.HasSemisimplePart x s)
    (ht : C.Semisimple t) (hc : ∀ y, Commute t y) :
    C.HasSemisimplePart (t * x) (t * s) := by
  obtain ⟨hs, y, hy, hsy, rfl⟩ := hx
  exact ⟨ht.mul_of_commute hs (hc s), y, hy, (hc y).mul_left hsy, (mul_assoc _ _ _).symm⟩

end Component

variable {G : MultipleGroup F}

theorem CentralTorus.semisimple_embed (Z : CentralTorus G) (i : G.Index)
    (z : rationalPoints Z.Z.toGrp) :
    (G.component i).Semisimple (rationalPoints.map (Z.embed i) z) := by
  intro n ρ
  rw [rationalPoints.map_apply, ← MatrixRepresentation.rationalMatrix_restrict ρ (Z.embed i) z,
    JordanComponents.rationalMatrix_eq_affineMatrix]
  let := Z.induced.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom Z.Z.toGrp.X.hom
  let f : CommAlgCat.of F F ⟶ CommAlgCat.of F (AlgebraicClosure F) :=
    CommAlgCat.ofHom (Algebra.ofId _ _)
  have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType Z.Z.toGrp
    Z.induced.isTorus.isMultiplicativeType (ρ.restrict (Z.embed i))
    ((algSpec _).map f.op ≫ rationalPointEquiv F Z.Z.toGrp.X z)
  rw [MatrixRepresentation.affineMatrix_naturality] at h
  exact h

theorem CentralTorus.hasSemisimplePart_embed (Z : CentralTorus G) (i : G.Index)
    (z : rationalPoints Z.Z.toGrp) {x s : (G.component i).points}
    (hx : (G.component i).HasSemisimplePart x s) :
    (G.component i).HasSemisimplePart (rationalPoints.map (Z.embed i) z * x)
      (rationalPoints.map (Z.embed i) z * s) :=
  hx.mul_central (Z.semisimple_embed i z) (fun y => commute_of_mem_center (Z.central i _ z) y)

end Langlands.Stabilization.Geometric
