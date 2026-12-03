import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.ClassFieldTheory.Local.Norms
import Mathlib.RingTheory.Norm.Transitivity
import Langlands.BaseChange.CyclicInductionCentralizer

/-! # Restriction of scalars and the commutant of a regular matrix -/

noncomputable section

namespace Langlands.BaseChange

open Matrix Module Topology
open Langlands.JacquetLanglands

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {d m : ℕ} (b : Basis (Fin d) F E)

/-- The basis of the column space over the base field used by the restriction embedding. -/
def restrictionColumnBasis : Basis (Fin (m * d)) F (Fin m → E) :=
  (b.smulTower' (Pi.basisFun E (Fin m))).reindex finProdFinEquiv

/-- The block matrix of restriction of scalars represents the same action on column vectors. -/
theorem restrictionMatrixAlgHom_eq_toMatrix (A : Matrix (Fin m) (Fin m) E) :
    restrictionMatrixAlgHom b m A =
      LinearMap.toMatrixAlgEquiv (restrictionColumnBasis (m := m) b)
        ((Matrix.toLinAlgEquiv' A).restrictScalars F) := by
  let c := b.smulTower' (Pi.basisFun E (Fin m))
  let L := Matrix.toLinAlgEquiv' A
  have hL : LinearMap.toMatrix (Pi.basisFun E (Fin m)) (Pi.basisFun E (Fin m)) L = A :=
    LinearMap.toMatrix'_toLin' A
  have heq : LinearMap.toMatrix c c (L.restrictScalars F) =
      (A.map (Algebra.leftMulMatrix b)).comp _ _ _ _ _ := by
    rw [LinearMap.restrictScalars_toMatrix, hL]
  ext i j
  change ((A.map (Algebra.leftMulMatrix b)).comp (Fin m) (Fin m) (Fin d) (Fin d) F)
      (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) = _
  rw [← heq, LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv_apply]
  simp only [restrictionColumnBasis, Basis.repr_reindex_apply, Basis.reindex_apply, c, L]

private theorem commute_of_mem_regular_commutant
    {A B C : Matrix (Fin (m * d)) (Fin (m * d)) F} (hA : A.charpoly.Separable)
    (hB : Commute B A) (hC : Commute C A) : Commute B C := by
  obtain ⟨_, _, _, hrange⟩ := regularMatrixCentralizerAlgebra F (m * d) A hA
  obtain ⟨p, rfl⟩ := (hrange B).2 hB
  obtain ⟨q, rfl⟩ := (hrange C).2 hC
  exact (Commute.all p q).map (charpolyRootEvaluation A)

/-- The entire matrix commutant of a regular restricted matrix is in the image of the
matrix restriction map. -/
theorem mem_range_of_commute_restriction {A : Matrix (Fin m) (Fin m) E}
    (hA : (restrictionMatrixAlgHom b m A).charpoly.Separable)
    {B : Matrix (Fin (m * d)) (Fin (m * d)) F}
    (hB : Commute B (restrictionMatrixAlgHom b m A)) :
    B ∈ Set.range (restrictionMatrixAlgHom b m) := by
  let e := Matrix.toLinAlgEquiv (restrictionColumnBasis (m := m) b)
  let L := e B
  have hscalar (a : E) : Commute L ((a • LinearMap.id : Module.End E (Fin m → E)).restrictScalars F) := by
    have hs := (Matrix.scalar_commute a (Commute.all a) A).map (restrictionMatrixAlgHom b m)
    have hc := (commute_of_mem_regular_commutant hA hB hs).map e
    rw [restrictionMatrixAlgHom_eq_toMatrix] at hc
    change Commute L (e (e.symm ((Matrix.toLinAlgEquiv' (Matrix.scalar (Fin m) a)).restrictScalars F))) at hc
    have hsc : Matrix.toLinAlgEquiv' (Matrix.scalar (Fin m) a) = a • LinearMap.id :=
      Matrix.toLin_scalar (Pi.basisFun E (Fin m)) a
    rw [e.apply_symm_apply, hsc] at hc
    exact hc
  let L' : Module.End E (Fin m → E) :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun a x => LinearMap.congr_fun (hscalar a).eq x }
  refine ⟨Matrix.toLinAlgEquiv'.symm L', ?_⟩
  rw [restrictionMatrixAlgHom_eq_toMatrix, AlgEquiv.apply_symm_apply]
  exact e.symm_apply_apply B

private theorem commute_iff_mem_glCentralizer {K : Type*} [Field K] {n : ℕ}
    (x γ : GeneralLinear n K) : Commute x γ ↔ x ∈ glCentralizer γ := by
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  rfl

private theorem restrictionEmbedding_injective : Function.Injective (restrictionEmbedding b m) := by
  intro x y h
  exact Units.ext (restrictionMatrixAlgHom_injective b (congrArg Units.val h))

private def restrictionCentralizerHom (γ : GeneralLinear m E) :
    glCentralizer γ →* glCentralizer (restrictionEmbedding b m γ) :=
  ((restrictionEmbedding b m).comp (glCentralizer γ).subtype).codRestrict _ fun x =>
    (commute_iff_mem_glCentralizer _ _).mp
      (((commute_iff_mem_glCentralizer _ _).mpr x.property).map (restrictionEmbedding b m))

/-- The centralizer is unchanged by restriction of scalars at a matrix regular over the base. -/
def restrictionCentralizerMulEquiv (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    glCentralizer γ ≃* glCentralizer (restrictionEmbedding b m γ) := by
  refine MulEquiv.ofBijective (restrictionCentralizerHom b γ) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (restrictionEmbedding_injective b (congrArg Subtype.val h))
  · intro y
    have hy := (commute_iff_mem_glCentralizer _ _).mpr y.property
    obtain ⟨x, hx⟩ := mem_range_of_commute_restriction b hγ (hy.map (Units.coeHom _))
    obtain ⟨z, hz⟩ := mem_range_of_commute_restriction b hγ (hy.inv_left.map (Units.coeHom _))
    have hxz : x * z = 1 := by
      apply restrictionMatrixAlgHom_injective b
      rw [map_mul, map_one, hx, hz]
      exact y.val.val_inv
    have hzx : z * x = 1 := by
      apply restrictionMatrixAlgHom_injective b
      rw [map_mul, map_one, hx, hz]
      exact y.val.inv_val
    let g : GeneralLinear m E := ⟨x, z, hxz, hzx⟩
    have hg : restrictionEmbedding b m g = y.val := Units.ext hx
    have hmem : g ∈ glCentralizer γ := by
      apply (commute_iff_mem_glCentralizer _ _).mp
      change g * γ = γ * g
      apply restrictionEmbedding_injective b
      rw [map_mul, map_mul, hg]
      exact hy.eq
    exact ⟨⟨g, hmem⟩, Subtype.ext hg⟩

@[simp]
theorem restrictionCentralizerMulEquiv_val (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) (x : glCentralizer γ) :
    (restrictionCentralizerMulEquiv b γ hγ x).val = restrictionEmbedding b m x.val := rfl

/-- The determinant character is trivial on a regular restricted centralizer when its
kernel is the norm subgroup. -/
theorem kappa_eq_one_on_restrictionCentralizer [FiniteDimensional F E] {κ : Fˣ →* Circle}
    (hκ : κ.ker = LocalClassField.normSubgroup F E) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ))
    (x : GeneralLinear (m * d) F) (hx : x ∈ glCentralizer (restrictionEmbedding b m γ)) :
    (κ.comp GeneralLinear.determinant) x = 1 := by
  obtain ⟨y, hy⟩ := (restrictionCentralizerMulEquiv b γ hγ).surjective ⟨x, hx⟩
  have heq : restrictionEmbedding b m y.val = x := congrArg Subtype.val hy
  rw [← heq]
  change κ (GeneralLinear.determinant (restrictionEmbedding b m y.val)) = 1
  rw [← MonoidHom.mem_ker, hκ, determinant_restrictionEmbedding]
  exact ⟨GeneralLinear.determinant y.val, rfl⟩

section Topology

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [IsModuleTopology F E]

/-- Restriction of scalars embeds the general linear group as a closed subgroup. -/
theorem isClosedEmbedding_restrictionEmbedding : IsClosedEmbedding (restrictionEmbedding b m) := by
  let : IsModuleTopology F (Matrix (Fin (m * d)) (Fin (m * d)) F) :=
    inferInstanceAs (IsModuleTopology F (Fin (m * d) → Fin (m * d) → F))
  let : IsModuleTopology F (Matrix (Fin m) (Fin m) E) :=
    inferInstanceAs (IsModuleTopology F (Fin m → Fin m → E))
  let f := (restrictionMatrixAlgHom b m).toLinearMap
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (restrictionMatrixAlgHom_injective b))
  have hleft : Function.LeftInverse r f := LinearMap.congr_fun hr
  exact (hleft.isClosedEmbedding (IsModuleTopology.continuous_of_linearMap r)
    (IsModuleTopology.continuous_of_linearMap f)).units_map

/-- Restriction of scalars identifies the two topological centralizers. -/
def restrictionCentralizerEquiv (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    glCentralizer γ ≃ₜ* glCentralizer (restrictionEmbedding b m γ) := by
  let e := restrictionCentralizerMulEquiv b γ hγ
  have he : IsEmbedding (fun x : glCentralizer γ => (e x).val) :=
    (isClosedEmbedding_restrictionEmbedding b).isEmbedding.comp IsEmbedding.subtypeVal
  refine { e with
    continuous_toFun := he.continuous.subtype_mk _
    continuous_invFun := ?_ }
  apply he.continuous_iff.mpr
  change Continuous (fun x => (e (e.symm x)).val)
  simpa only [MulEquiv.apply_symm_apply] using
    (continuous_subtype_val : Continuous (Subtype.val : glCentralizer (restrictionEmbedding b m γ) → _))

end Topology

end Langlands.BaseChange
