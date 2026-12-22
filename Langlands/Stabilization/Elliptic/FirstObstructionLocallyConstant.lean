import Langlands.GroupScheme.TensorGaloisPoint
import Langlands.GroupScheme.AffineCoordinatesFiniteType
import Langlands.CommutativeAlgebra.FiniteTensorIdealModel
import Langlands.Endoscopy.TwistedConjugacy
import Mathlib.FieldTheory.KrullTopology

/-! # Local constancy of Galois conjugation on tensor-valued points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.TensorGaloisPoint

variable (k K A : Type u) [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]

/-- Conjugation by an automorphism fixing an intermediate field `E` fixes the image of
`E ⊗ A` in `K ⊗ A`. -/
theorem coefficientConjugate_map_val (E : IntermediateField k K) (σ : K ≃ₐ[k] K)
    (hσ : σ ∈ E.fixingSubgroup) (y : E ⊗[k] A) :
    coefficientConjugate k K A σ (Algebra.TensorProduct.map E.val (AlgHom.id k A) y) =
      Algebra.TensorProduct.map E.val (AlgHom.id k A) y := by
  induction y using TensorProduct.inductionOn with
  | tmul e a =>
    rw [Algebra.TensorProduct.map_tmul, coefficientConjugate_tmul]
    congr 1
    exact (IntermediateField.mem_fixingSubgroup_iff E σ).1 hσ e e.2
  | add y y' hy hy' => simp only [map_add, hy, hy']

/-- A point over `K ⊗ A` of an affine group of finite type over `k`, with `K/k` algebraic, is
fixed by every automorphism of `K/k` fixing a suitable finite-dimensional subextension. -/
theorem exists_conjugate_eq [Algebra.IsAlgebraic k K] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (x : Lie.AffinePoints G (K ⊗[k] A)) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ σ ∈ E.fixingSubgroup, conjugate k K A G σ x = x := by
  classical
  have hfin := AffineCoordinates.algebraFiniteType G
  obtain ⟨s, hs⟩ := hfin.out
  obtain ⟨E, hE, hrange⟩ :=
    CommutativeAlgebra.TensorIdealDescent.exists_finiteDimensional_finset_subset_range k K A
      (s.image (CocharacterDatum.coord x).hom)
  refine ⟨E, hE, fun σ hσ => CocharacterDatum.coord_injective ?_⟩
  rw [conjugate, CocharacterDatum.coord_affineMap]
  apply CommAlgCat.hom_ext
  refine AlgHom.ext_of_adjoin_eq_top hs fun c hc => ?_
  obtain ⟨y, hy⟩ := hrange _ (Finset.mem_image_of_mem _ hc)
  change coefficientConjugate k K A σ ((CocharacterDatum.coord x).hom c) =
    (CocharacterDatum.coord x).hom c
  rw [← hy]
  exact coefficientConjugate_map_val k K A E σ hσ y

end Langlands.GroupScheme.TensorGaloisPoint

namespace Langlands.Endoscopy.TwistedConjugacy

/-- A cocycle on a topological group which is trivial on an open neighbourhood of the identity
is locally constant: it is constant on the left translates of that neighbourhood. -/
theorem isLocallyConstant_of_eq_one {Γ M : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Group M] [MulDistribMulAction Γ M] (z : Cocycle Γ M) (U : Set Γ)
    (hU : IsOpen U) (h1 : (1 : Γ) ∈ U) (hz : ∀ τ ∈ U, z.val τ = 1) :
    IsLocallyConstant z.val := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  refine ⟨(fun τ => σ * τ) '' U, isOpenMap_mul_left σ U hU, ⟨1, h1, mul_one σ⟩, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  rw [z.property, hz τ hτ, smul_one, mul_one]

end Langlands.Endoscopy.TwistedConjugacy
