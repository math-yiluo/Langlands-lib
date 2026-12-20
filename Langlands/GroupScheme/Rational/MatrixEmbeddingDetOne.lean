import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness

/-! # The topology of determinant-one matrix representations -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry Topology MulOpposite
open Langlands.AlgebraicGeometry.PointTopology
open scoped Matrix

namespace Langlands.GroupScheme.MatrixRepresentation

/-- The entrywise topology detects embeddings into the determinant-one locus. -/
def MatrixEmbeddingDetOneStatement : Prop :=
  ∀ {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {n : Type v} [Fintype n] [DecidableEq n] {X : Type w} [TopologicalSpace X]
    {f : X → GL n R}, IsEmbedding f → (∀ x, (f x : Matrix n n R).det = 1) →
      IsEmbedding (fun x => (f x : Matrix n n R))

/-- On matrices of determinant one, the matrix entries alone recover the
topology induced from the general linear group. -/
theorem isEmbedding_val_of_det_eq_one
    {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {n : Type v} [Fintype n] [DecidableEq n] {X : Type w} [TopologicalSpace X]
    {f : X → GL n R} (hf : IsEmbedding f)
    (hdet : ∀ x, (f x : Matrix n n R).det = 1) :
    IsEmbedding (fun x => (f x : Matrix n n R)) := by
  let g := fun A : Matrix n n R => (A, op A.adjugate)
  have hg : Continuous g :=
    continuous_id.prodMk (continuous_op.comp continuous_id.matrix_adjugate)
  have heq : g ∘ (fun x => (f x : Matrix n n R)) =
      Units.embedProduct (Matrix n n R) ∘ f := by
    funext x
    change (_, op (f x : Matrix n n R).adjugate) =
      ((f x : Matrix n n R), op (↑(f x)⁻¹ : Matrix n n R))
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, hdet x, Ring.inverse_one, one_smul]
  refine IsEmbedding.of_comp (Units.continuous_val.comp hf.continuous) hg ?_
  rw [heq]
  exact Units.isEmbedding_embedProduct.comp hf

theorem matrixEmbeddingDetOne : MatrixEmbeddingDetOneStatement.{u, v, w} := by
  intro R _ _ _ n _ _ X _ f hf hdet
  exact isEmbedding_val_of_det_eq_one hf hdet

/-- A closed representation with determinant one embeds the rational points
into the space of matrices with its entrywise topology. -/
theorem isEmbedding_rationalMatrix_val
    {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] {N : ℕ}
    (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ)
    (hdet : ∀ g : rationalPoints G, (ρ.rationalMatrix g : Matrix (Fin N) (Fin N) F).det = 1) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    IsEmbedding (fun g => (ρ.rationalMatrix g : Matrix (Fin N) (Fin N) F)) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  exact isEmbedding_val_of_det_eq_one (ρ.isClosedEmbedding_rationalMatrix hρ).isEmbedding hdet

end Langlands.GroupScheme.MatrixRepresentation
