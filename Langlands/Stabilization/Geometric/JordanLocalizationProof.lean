import Langlands.Stabilization.Geometric.JordanLocalization
import Langlands.Stabilization.Geometric.Descent.JordanPart
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.GroupScheme.Torus.RationalCharacterSeparation
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity

noncomputable section

universe u

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LinearAlgebra Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.Geometric

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
  {C : Component F} {D : Component K} {n : ℕ}

private theorem local_matrix (l : ComponentLocalization C D) (ρ : MatrixRepresentation C.G (Fin n))
    (x : C.points) :
    ((ρ.baseChange (algebraBaseMap F K)).restrict l.iso.inv).rationalMatrix (l.onPoints x) =
      Matrix.GeneralLinearGroup.map (algebraMap F K) (ρ.rationalMatrix x) := by
  rw [ComponentLocalization.onPoints, MonoidHom.comp_apply, rationalPoints.map_apply,
    MatrixRepresentation.rationalMatrix_restrict, Category.assoc, ← Grp.comp_hom_hom,
    Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id,
    RationalCharacterSeparation.rationalExtend_eq_geometricRationalPointHom,
    geometricRationalPointHom_apply]
  exact ρ.rationalMatrix_baseChange_geometricRationalPoint x

private theorem local_mono (l : ComponentLocalization C D) (ρ : MatrixRepresentation C.G (Fin n))
    [Mono ρ.hom.hom] :
    Mono ((ρ.baseChange (algebraBaseMap F K)).restrict l.iso.inv).hom.hom := by
  let b := algebraBaseMap F K
  let : Mono ((GroupScheme.baseChange b).map ρ).hom.hom := Functor.map_mono (Over.pullback b) ρ.hom.hom
  simp only [MatrixRepresentation.restrict, MatrixRepresentation.baseChange, Grp.comp_hom_hom]
  infer_instance

/-- Compare two given decompositions through a single faithful representation. -/
theorem jordanLocalization : JordanLocalizationStatement.{u} := by
  intro F K _ _ _ _ _ C D l x s t hx ht
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  obtain ⟨n, ρ, hρ⟩ := exists_mono_matrixRepresentation (G := C.G)
  let τ := (ρ.baseChange (algebraBaseMap F K)).restrict l.iso.inv
  let : Mono τ.hom.hom := local_mono l ρ
  apply τ.rationalMatrix_injective
  apply Units.ext
  apply Matrix.toLinAlgEquiv'.injective
  refine Eq.trans ?_ (ht.linearAction_eq τ)
  obtain ⟨hs, y, hy, hc, rfl⟩ := hx
  let a := (D.linearAction τ).comp l.onPoints
  have h₁ : (a s).IsSemisimple := by
    change Module.End.IsSemisimple (Matrix.toLin' (τ.rationalMatrix (l.onPoints s)).val)
    rw [show τ.rationalMatrix (l.onPoints s) = _ from local_matrix l ρ s]
    exact (BaseChange.isSemisimple_toLin'_map_iff (algebraMap F K) (ρ.rationalMatrix s).val).mpr
      (((C.semisimple_iff _).mp hs) n ρ)
  have h₂ : IsNilpotent (a y - 1) := by
    change IsNilpotent (Matrix.toLinAlgEquiv' (τ.rationalMatrix (l.onPoints y)).val - 1)
    rw [show τ.rationalMatrix (l.onPoints y) = _ from local_matrix l ρ y]
    let φ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin n) (Fin n) K := (Algebra.ofId F K).mapMatrix
    have hn := ((hy n ρ).map φ).map
      (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K))
    simp only [map_sub, map_one] at hn
    exact hn
  have h₃ := (hc.map a).sub_right (Commute.one_right (a s))
  symm
  refine jordanSemisimplePart_eq_of_decomposition (a (s * y)) (a s * (a y - 1)) (a s)
    (h₃.isNilpotent_mul_left h₂) h₁ (Commute.mul_left rfl h₃.symm) ?_
  rw [map_mul, mul_sub, mul_one, sub_add_cancel]

end Langlands.Stabilization.Geometric
