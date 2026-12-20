import Langlands.Ngo.Hitchin.PicardCoinvariants
import Langlands.Ngo.Hitchin.InducedDegree

/-! # Integral matrices on powers of restricted units -/

noncomputable section
universe u v w t
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {I : Type v} [Fintype I] {N : Type w} [AddCommGroup N]
  {Γ : Type t} [Group Γ] [Fintype Γ]

namespace PowerCoordinates

section Matrices
variable {S : Scheme.{u}} {J K W : CommGroupScheme S} (D : PowerCoordinates J K I)
    (b : Module.Basis I ℤ N)

/-- Assemble a map out of a power by its restrictions to the factors. -/
def assemble (a : I → (J ⟶ W)) : K ⟶ W := ∑ i, D.proj i ≫ a i

theorem single_assemble (a : I → (J ⟶ W)) (i : I) :
    D.single i ≫ D.assemble a = a i := by
  rw [assemble, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← Category.assoc, D.diag, Category.id_comp]
  · intro j _ h
    rw [← Category.assoc, D.offDiag i j h.symm, Limits.zero_comp]
  · simp

/-- The cocharacter with coordinates given by `n`, applied to the factor group. -/
def column (n : N) : J ⟶ K := ∑ i, b.repr n i • D.single i

theorem column_proj (n : N) (i : I) : D.column b n ≫ D.proj i = b.repr n i • 𝟙 J := by
  rw [column, Preadditive.sum_comp, Finset.sum_eq_single i]
  · rw [Preadditive.zsmul_comp, D.diag]
  · intro j _ h
    rw [Preadditive.zsmul_comp, D.offDiag j i h, smul_zero]
  · simp

/-- Apply `e` in every coordinate and the integral matrix of `L` in the basis `b`. -/
def matrix (L : N →ₗ[ℤ] N) (e : J ⟶ J) : K ⟶ K :=
  D.assemble fun i => e ≫ D.column b (L (b i))

/-- Relations for the action on the power with simultaneous change of the factor. -/
def differences (C : PowerCoordinates K W Γ) (ρ : Representation ℤ Γ N)
    (e : Γ → (J ⟶ J)) : W ⟶ K :=
  C.assemble fun g => D.matrix b (ρ g) (e g) - 𝟙 K

end Matrices

section Degree
variable {k : Type u} [Field k] {Y : Over (Spec (.of k))}
  {J K W : CommGroupScheme Y.left}
  [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
  [IsAffineHom W.X.hom] [Smooth W.X.hom]
  (D : PowerCoordinates J K I) (d : picardComponents Y J ≃+ ℤ) (b : Module.Basis I ℤ N)

/-- Degrees of all coordinates expressed in the chosen basis. -/
def latticeDegree : picardComponents Y K ≃+ N :=
  (D.components.trans (AddEquiv.piCongrRight fun _ => d)).trans b.equivFun.symm.toAddEquiv

theorem latticeDegree_apply (x : picardComponents Y K) :
    D.latticeDegree d b x = ∑ i, d (picardComponentsMap Y (D.proj i) x) • b i :=
  b.equivFun_symm_apply _

theorem latticeDegree_column (n : N) (x : picardComponents Y J) :
    D.latticeDegree d b (picardComponentsMap Y (D.column b n) x) = d x • n := by
  rw [latticeDegree_apply]
  conv_rhs => rw [← b.sum_repr n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← picardComponentsMap_comp, column_proj]
  change d (picardEvaluation Y J x (b.repr n i • 𝟙 J)) • b i = _
  rw [map_zsmul, map_zsmul, smul_comm (d x)]
  change (b.repr n i • d (picardComponentsMap Y (𝟙 J) x)) • b i = _
  rw [picardComponentsMap_id, smul_smul, zsmul_eq_mul, Int.cast_id]

theorem latticeDegree_matrix (L : N →ₗ[ℤ] N) (e : J ⟶ J)
    (he : ∀ z, d (picardComponentsMap Y e z) = d z) (x : picardComponents Y K) :
    D.latticeDegree d b (picardComponentsMap Y (D.matrix b L e) x) = L (D.latticeDegree d b x) := by
  conv_rhs => rw [latticeDegree_apply, map_sum]
  conv_lhs => rw [← D.decompose x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← picardComponentsMap_comp, matrix, single_assemble, picardComponentsMap_comp,
    latticeDegree_column, he, map_smul]

/-- The degree presentation for a power of groups with one integer degree each. -/
def degreeRelations (C : PowerCoordinates K W Γ) (ρ : Representation ℤ Γ N)
    (e : Γ → (J ⟶ J)) (he : ∀ g z, d (picardComponentsMap Y (e g) z) = d z) :
    DegreeRelations Y ρ (D.differences b C ρ e) :=
  DegreeRelations.ofAction C (D.latticeDegree d b) (fun g => D.matrix b (ρ g) (e g))
    (fun g => D.latticeDegree_matrix d b _ _ (he g)) (fun g => C.single_assemble _ g)

end Degree
end PowerCoordinates

/-- Degree relations for the differences of the simultaneous deck and lattice actions. -/
def UnitRestriction.degreeRelations {k : Type u} [Field k] [IsAlgClosed k]
    {Z Y : Over (Spec (.of k))} [IsIntegral Z.left] [IsProper Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] (p : Z ⟶ Y)
    [IsFinite p.left] [Flat p.left] [LocallyOfFinitePresentation p.left]
    {J K W : CommGroupScheme Y.left}
    [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
    [IsAffineHom W.X.hom] [Smooth W.X.hom]
    (E : UnitRestriction p.left J) (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N)
    (C : PowerCoordinates K W Γ) (ρ : Representation ℤ Γ N)
    (i : Γ → (Z.left ⟶ Z.left)) [∀ g, IsIso (i g)] (hi : ∀ g, i g ≫ p.left = p.left) :
    DegreeRelations Y ρ (D.differences b C ρ fun g => E.deckMap (i g) (hi g)) :=
  D.degreeRelations (E.degree p) b C ρ _ (fun g => E.degree_deckMap p (i g) (hi g))

end Langlands.Ngo.Hitchin
