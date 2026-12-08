import Langlands.Representation.RealReductive.UnitaryCartan
import Langlands.Representation.RealReductive.UnitaryCentralizerBlocks
import Mathlib.Topology.Algebra.Group.Units

/-!
# The product group of the diagonal unitary centralizer

The block decomposition of the diagonal commutant gives a topological group
isomorphism between the centralizer and a product of the unitary groups of its
eigenvalue blocks. On the matrix algebras the embedding preserves the signature
adjoint and expresses the ambient trace pairing as the sum of the block pairings.
-/

open Matrix Topology Langlands.Shimura Langlands.TraceFormula
open scoped Classical Matrix.Norms.Elementwise

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

/-- Matrices in the eigenvalue blocks of each factor. -/
abbrev UnitaryProductBlockMatrices (a : ι → Fin n → ℂ) :=
  ∀ i, UnitaryBlockMatrices (a i)

local notation "A" => ProductMatrices ι n
local notation "B" => UnitaryProductBlockMatrices a
local notation "G" => productUnitaryGroup ι n p

/-- Assemble the diagonal blocks in every factor of the unitary group. -/
def unitaryProductBlockEmbedding : B →ₐ[ℝ] A where
  __ := RingHom.pi fun i => (unitaryBlockEmbedding (a i)).comp (Pi.evalRingHom _ i)
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    funext i
    change unitaryBlockEmbedding (a i) (r • 1) = r • (1 : Matrix (Fin n) (Fin n) ℂ)
    rw [← map_one (unitaryBlockEmbedding (a i))]
    ext j k
    simp only [unitaryBlockEmbedding_apply, Matrix.reindex_apply, Matrix.blockDiagonal'_smul,
      Matrix.submatrix_apply, Matrix.smul_apply]

@[simp] theorem unitaryProductBlockEmbedding_apply (X : B) (i : ι) :
    unitaryProductBlockEmbedding a X i = unitaryBlockEmbedding (a i) (X i) := rfl

/-- The product of the usual signature adjoints of the eigenvalue blocks. -/
def unitaryProductBlockAdjoint : AlgebraInvolution ℝ B :=
  AlgebraInvolution.pi fun i => AlgebraInvolution.pi fun c =>
    signatureAdjoint (unitaryClusterSize (a i) c) (unitaryClusterSignature (a i) (p i) c)

theorem unitaryProductBlockEmbedding_adjoint (X : B) :
    unitaryProductBlockEmbedding a (unitaryProductBlockAdjoint a p X) =
      productUnitaryInvolution ι n p (unitaryProductBlockEmbedding a X) := by
  funext i
  exact (signatureAdjoint_unitaryBlockEmbedding (a i) (p i) (X i)).symm

theorem unitaryProductBlockEmbedding_isEmbedding :
    IsEmbedding (unitaryProductBlockEmbedding a) :=
  (show Function.LeftInverse (fun X : A => fun i => unitaryMatrixBlocks (a i) (X i))
      (unitaryProductBlockEmbedding a) from fun X =>
    funext fun i => unitaryMatrixBlocks_embedding (a i) (X i)).isEmbedding
    (continuous_pi fun i => (continuous_unitaryMatrixBlocks (a i)).comp (continuous_apply i))
    (continuous_pi fun i => (continuous_unitaryBlockEmbedding (a i)).comp (continuous_apply i))

theorem re_trace_mul_unitaryProductBlockEmbedding [Fintype ι] (X Y : B) :
    (∑ i, (Matrix.trace (unitaryProductBlockEmbedding a X i *
      unitaryProductBlockEmbedding a Y i)).re) =
      ∑ i, ∑ c, (Matrix.trace (X i c * Y i c)).re := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [unitaryProductBlockEmbedding_apply, ← map_mul, trace_unitaryBlockEmbedding,
    Complex.re_sum, Pi.mul_apply]

private def unitaryProductBlockToGroup :
    (unitaryProductBlockAdjoint a p).unitary →* G :=
  ((Units.map (unitaryProductBlockEmbedding a).toMonoidHom).comp
    (unitaryProductBlockAdjoint a p).unitary.subtype).codRestrict _ fun x => by
      apply (AlgebraInvolution.mem_unitary_iff _ _).mpr
      change unitaryProductBlockEmbedding a x.val.val *
        productUnitaryInvolution ι n p (unitaryProductBlockEmbedding a x.val.val) = 1
      rw [← unitaryProductBlockEmbedding_adjoint, ← map_mul,
        (AlgebraInvolution.mem_unitary_iff _ _).mp x.property, map_one]

variable {a p}

private theorem mem_unitaryPointCentralizer_iff {z x : G}
    (ha : ∀ i, unitaryMatrices ι n p z i = Matrix.diagonal (a i)) :
    x ∈ pointCentralizer ι n p z ↔
      ∀ i, Commute (unitaryMatrices ι n p x i) (Matrix.diagonal (a i)) := by
  change x ∈ twistedCentralizer (MonoidHom.id G) z ↔ _
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h i
    have hi := congrArg (fun y : G => unitaryMatrices ι n p y i) h
    change unitaryMatrices ι n p x i * unitaryMatrices ι n p z i =
      unitaryMatrices ι n p z i * unitaryMatrices ι n p x i at hi
    rw [ha i] at hi
    exact hi
  · intro h
    apply Subtype.ext
    apply Units.ext
    funext i
    change unitaryMatrices ι n p x i * unitaryMatrices ι n p z i =
      unitaryMatrices ι n p z i * unitaryMatrices ι n p x i
    rw [ha i]
    exact (h i).eq

private def unitaryProductBlockToCentralizer {z : G}
    (ha : ∀ i, unitaryMatrices ι n p z i = Matrix.diagonal (a i)) :
    (unitaryProductBlockAdjoint a p).unitary →* pointCentralizer ι n p z :=
  (unitaryProductBlockToGroup a p).codRestrict _ fun x =>
    (mem_unitaryPointCentralizer_iff (a := a) (p := p) ha).mpr fun i => by
      change Commute (unitaryBlockEmbedding (a i) (x.val.val i)) (Matrix.diagonal (a i))
      exact unitaryBlockEmbedding_commutes (a i) _

private theorem isEmbedding_unitaryProductBlockToCentralizer {z : G}
    (ha : ∀ i, unitaryMatrices ι n p z i = Matrix.diagonal (a i)) :
    IsEmbedding (unitaryProductBlockToCentralizer ha) :=
  (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).mp
    ((unitaryProductBlockEmbedding_isEmbedding a).units_map.comp IsEmbedding.subtypeVal)

private theorem surjective_unitaryProductBlockToCentralizer {z : G}
    (ha : ∀ i, unitaryMatrices ι n p z i = Matrix.diagonal (a i)) :
    Function.Surjective (unitaryProductBlockToCentralizer ha) := by
  intro g
  let e := unitaryProductBlockEmbedding a
  have he := (unitaryProductBlockEmbedding_isEmbedding a).injective
  let X : B := fun i => unitaryMatrixBlocks (a i) (unitaryMatrices ι n p g.val i)
  let Y : B := fun i => unitaryMatrixBlocks (a i) (unitaryMatrices ι n p (g⁻¹).val i)
  have hX : e X = g.val.val.val := funext fun i =>
    unitaryBlockEmbedding_matrixBlocks (a i) ((mem_unitaryPointCentralizer_iff ha).mp g.property i)
  have hY : e Y = (g.val.val⁻¹ : Aˣ).val := funext fun i =>
    unitaryBlockEmbedding_matrixBlocks (a i)
      ((mem_unitaryPointCentralizer_iff ha).mp (g⁻¹).property i)
  let u : Bˣ :=
    { val := X
      inv := Y
      val_inv := he (by rw [map_mul, hX, hY, map_one]; exact g.val.val.mul_inv)
      inv_val := he (by rw [map_mul, hY, hX, map_one]; exact g.val.val.inv_mul) }
  have hu : u ∈ (unitaryProductBlockAdjoint a p).unitary := by
    apply (AlgebraInvolution.mem_unitary_iff _ _).mpr
    apply he
    change e (X * unitaryProductBlockAdjoint a p X) = e 1
    rw [map_mul, unitaryProductBlockEmbedding_adjoint, hX, map_one]
    exact (AlgebraInvolution.mem_unitary_iff _ _).mp g.val.property
  refine ⟨⟨u, hu⟩, ?_⟩
  exact Subtype.ext (Subtype.ext (Units.ext hX))

/-- Block embedding gives the unitary centralizer of the diagonal element. -/
def unitaryProductBlockCentralizerEquiv {z : G}
    (ha : ∀ i, unitaryMatrices ι n p z i = Matrix.diagonal (a i)) :
    (unitaryProductBlockAdjoint a p).unitary ≃ₜ* pointCentralizer ι n p z := by
  let m := unitaryProductBlockToCentralizer ha
  have he := isEmbedding_unitaryProductBlockToCentralizer ha
  let e := MulEquiv.ofBijective m ⟨he.injective, surjective_unitaryProductBlockToCentralizer ha⟩
  refine { __ := e, continuous_toFun := he.continuous, continuous_invFun := ?_ }
  apply he.isInducing.continuous_iff.mpr
  change Continuous (e ∘ e.symm)
  have hcomp : e ∘ e.symm = id := funext e.apply_symm_apply
  rw [hcomp]
  exact continuous_id

@[simp] theorem unitaryMatrices_productBlockCentralizerEquiv {z : G}
    (ha : ∀ i, unitaryMatrices ι n p z i = Matrix.diagonal (a i))
    (x : (unitaryProductBlockAdjoint a p).unitary) :
    unitaryMatrices ι n p (unitaryProductBlockCentralizerEquiv ha x).val =
      unitaryProductBlockEmbedding a x.val.val := rfl

end

end Langlands.RealReductive
