import Langlands.Representation.RealReductive.UnitaryCentralizerProduct
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lie algebra coordinates for a diagonal unitary centralizer

The skew space of the block adjoint identifies with the centralizer Lie algebra.
The identification preserves the trace pairing and intertwines the exponentials.
-/

open Matrix MeasureTheory Topology Langlands.Shimura
open scoped Classical Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "A" => ProductMatrices ι n
local notation "B" => UnitaryProductBlockMatrices a
local notation "G" => productUnitaryGroup ι n p

/-- The product of the skew spaces of the signature adjoints on the diagonal blocks. -/
def unitaryProductBlockLie : Submodule ℝ B :=
  LinearMap.ker (LinearMap.id + (unitaryProductBlockAdjoint a p).linear)

theorem mem_unitaryProductBlockLie_iff {X : B} :
    X ∈ unitaryProductBlockLie a p ↔ unitaryProductBlockAdjoint a p X = -X := by
  change X + unitaryProductBlockAdjoint a p X = 0 ↔ _
  exact add_eq_zero_iff_eq_neg'

private theorem mem_centralizerLie_diagonal_iff {δ X : A}
    (ha : ∀ i, δ i = Matrix.diagonal (a i)) :
    X ∈ centralizerLie ι n p δ ↔
      productUnitaryInvolution ι n p X = -X ∧ ∀ i, Commute (X i) (Matrix.diagonal (a i)) := by
  change (X + productUnitaryInvolution ι n p X = 0 ∧ X ∈ Subalgebra.centralizer ℝ {δ}) ↔ _
  refine and_congr add_eq_zero_iff_eq_neg' ?_
  rw [Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h i
    change X i * Matrix.diagonal (a i) = Matrix.diagonal (a i) * X i
    rw [← ha i]
    exact congrFun h.symm i
  · intro h
    exact funext fun i => by
      change δ i * X i = X i * δ i
      rw [ha i]
      exact (h i).eq.symm

variable {a p}

private def unitaryProductBlockLieToCentralizer {δ : A}
    (ha : ∀ i, δ i = Matrix.diagonal (a i)) :
    unitaryProductBlockLie a p →ₗ[ℝ] centralizerLie ι n p δ :=
  ((unitaryProductBlockEmbedding a).toLinearMap.domRestrict _).codRestrict _ fun X => by
    apply (mem_centralizerLie_diagonal_iff a p ha).mpr
    refine ⟨?_, fun i => unitaryBlockEmbedding_commutes (a i) (X.val i)⟩
    change productUnitaryInvolution ι n p (unitaryProductBlockEmbedding a X.val) =
      -unitaryProductBlockEmbedding a X.val
    rw [← unitaryProductBlockEmbedding_adjoint,
      (mem_unitaryProductBlockLie_iff a p).mp X.property, map_neg]

/-- The skew block matrices provide linear coordinates for the centralizer Lie algebra. -/
def unitaryProductBlockLieEquiv {δ : A} (ha : ∀ i, δ i = Matrix.diagonal (a i)) :
    unitaryProductBlockLie a p ≃ₗ[ℝ] centralizerLie ι n p δ := by
  let e := unitaryProductBlockEmbedding a
  have he := (unitaryProductBlockEmbedding_isEmbedding a).injective
  apply LinearEquiv.ofBijective (unitaryProductBlockLieToCentralizer ha)
  constructor
  · intro X Y h
    exact Subtype.ext (he (congrArg Subtype.val h))
  · intro Y
    have hY := (mem_centralizerLie_diagonal_iff a p ha).mp Y.property
    let X : B := fun i => unitaryMatrixBlocks (a i) (Y.val i)
    have hX : e X = Y.val := funext fun i =>
      unitaryBlockEmbedding_matrixBlocks (a i) (hY.2 i)
    have hskew : X ∈ unitaryProductBlockLie a p := by
      apply (mem_unitaryProductBlockLie_iff a p).mpr
      apply he
      change unitaryProductBlockEmbedding a (unitaryProductBlockAdjoint a p X) = e (-X)
      rw [unitaryProductBlockEmbedding_adjoint, map_neg, hX, hY.1]
    exact ⟨⟨X, hskew⟩, Subtype.ext hX⟩

@[simp] theorem unitaryProductBlockLieEquiv_coe {δ : A}
    (ha : ∀ i, δ i = Matrix.diagonal (a i)) (X : unitaryProductBlockLie a p) :
    ((unitaryProductBlockLieEquiv ha X).val : A) = unitaryProductBlockEmbedding a X.val := rfl

theorem unitaryProductBlockEmbedding_exp [Fintype ι] (X : B) :
    unitaryProductBlockEmbedding a (NormedSpace.exp X) =
      NormedSpace.exp (unitaryProductBlockEmbedding a X) :=
  NormedSpace.map_exp (unitaryProductBlockEmbedding a)
    (unitaryProductBlockEmbedding_isEmbedding a).continuous X

end

end Langlands.RealReductive
