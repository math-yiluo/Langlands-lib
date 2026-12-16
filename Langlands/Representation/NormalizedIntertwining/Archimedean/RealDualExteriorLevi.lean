import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorBlockTranslation

/-! # Two real Levi blocks acting on a shifted dual exterior power -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open TranslationSplit TranslationFrame HighestStep
open scoped TensorProduct Matrix.Norms.Operator Matrix
open private levi_restricts diag_projector diagonalPart_projector from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorBlockTranslation
open private pullDerivative from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorDerivative
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} {i j : Fin B.length}
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ
local notation "MatC" => Matrix (Fin N) (Fin N) ℂ

private theorem wedge_compact (r : ℕ) (c : ℂ) (k : unitaryCompact ℝ N) :
    (shiftedWedgePair N r c).groupAction (realCompactMap N k) =
      dualPull r (↑(complexMatrix k.val)⁻¹ : MatC) := rfl

theorem shiftedWedge_real (r : ℕ) (c : ℂ) (a : Mat) :
    (shiftedWedgePair N r c).lieAction (realBlockDirection a) = shiftedLie r c (a.map Complex.ofReal) := by
  rw [← shiftedLie_eq,realBlockDirection,realOrdinaryLieMatrix_tmul,one_smul]

private theorem derivation_one (r : ℕ) :
    exteriorPowerDerivation r (1 : Module.End ℂ (Fin N → ℂ)) =
      (r : ℂ) • (1 : Module.End ℂ (Wedge N r)) := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun x => ?_)
  simp [exteriorPowerDerivation_apply_ιMulti,Nat.cast_smul_eq_nsmul]

theorem shiftedWedge_scalar (r : ℕ) (c : ℂ) (z : ℝ) :
    (shiftedWedgePair N r c).lieAction (realBlockDirection (Matrix.diagonal (fun _ => z))) =
      (((N : ℂ) * c - r) * z) • (1 : Module.End ℂ (dualWedge N r)) := by
  have he : (Matrix.diagonal (fun _ : Fin N => z)).map Complex.ofReal = (z : ℂ) • (1 : MatC) := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [shiftedWedge_real,he,shiftedLie,pullDerivative,map_smul,map_one,map_smul,derivation_one,
    Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin]
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp [LinearMap.dualMap_apply]
  ring


theorem translationBlockSplit_covers (hij : i < j) (hc : ∀ k, k = i ∨ k = j) :
    (translationBlockSplit hij).Covers := by
  intro x
  obtain ⟨⟨k,z⟩,rfl⟩ := B.indexEquiv.surjective x
  rcases hc k with rfl | rfl
  · exact Or.inl ⟨z,rfl⟩
  · exact Or.inr ⟨z,rfl⟩

private theorem diagonal_rows (a : Mat) (k : Fin B.length) (x : Fin N) (y : Fin (B.size k))
    (h : ((realDiagonalPart B a).map Complex.ofReal)ᵀ x (B.index k y) ≠ 0) :
    ∃ z, B.index k z = x := by
  obtain ⟨⟨l,z⟩,rfl⟩ := B.indexEquiv.surjective x
  by_cases hkl : k = l
  · subst l; exact ⟨z,rfl⟩
  · apply False.elim ∘ h
    change ((if B.coordinateBlock (B.index k y) = B.coordinateBlock (B.index l z)
      then a (B.index k y) (B.index l z) else 0 : ℝ) : ℂ) = 0
    simp [coordinateBlock_index,hkl]

private theorem diagonal_block (a : Mat) (k : Fin B.length) :
    ((realDiagonalPart B a).map Complex.ofReal).submatrix (B.index k) (B.index k) =
    (diagBlock B a k).map Complex.ofReal := by
  ext x y
  simp [realDiagonalPart,coordinateBlock_index,diagBlock]

private theorem trace_blocks (hij : i < j) (hc : ∀ k, k = i ∨ k = j) (a : Mat) :
    ((realDiagonalPart B a).map Complex.ofReal).trace =
      ((diagBlock B a i).map Complex.ofReal).trace + ((diagBlock B a j).map Complex.ofReal).trace := by
  have huniv : (Finset.univ : Finset (Fin B.length)) = {i,j} := by ext k; simp [hc k]
  rw [← diagonal_block,← diagonal_block,Matrix.trace,← Equiv.sum_comp B.indexEquiv,
    Fintype.sum_sigma,huniv,Finset.sum_pair hij.ne]
  rfl

theorem dualExterior_compact (hij : i < j) (p q : ℕ) (c : ℂ) (u : leviCompact ℝ B) (y) :
    (translationBlockSplit hij).dualInclusion p q (TensorProduct.map
      ((shiftedWedgePair _ p c).groupAction (realCompactMap _ (realCompactBlock u i)))
      ((shiftedWedgePair _ q c).groupAction (realCompactMap _ (realCompactBlock u j))) y) =
    (shiftedWedgePair N (p+q) c).groupAction (realCompactLeviMap B u) ((translationBlockSplit hij).dualInclusion p q y) := by
  rw [wedge_compact,wedge_compact,
    show realCompactLeviMap B u = realCompactMap N (compactLeviInclusion B u) from rfl,wedge_compact]
  obtain ⟨_,hX,_,_,hl,hr⟩ := levi_restricts hij u.val
  exact (translationBlockSplit hij).dualInclusion_pull _ hX _ _ hl hr y

theorem dualExterior_diagonal (hij : i < j) (hc : ∀ k, k = i ∨ k = j)
    (p q : ℕ) (c : ℂ) (a : Mat) (y) :
    (translationBlockSplit hij).dualInclusion p q (leviTensorSum
      ((shiftedWedgePair _ p c).lieAction (realBlockDirection (diagBlock B a i)))
      ((shiftedWedgePair _ q c).lieAction (realBlockDirection (diagBlock B a j))) y) =
    (shiftedWedgePair N (p+q) c).lieAction (realBlockDirection (realDiagonalPart B a))
      ((translationBlockSplit hij).dualInclusion p q y) := by
  rw [shiftedWedge_real,shiftedWedge_real,shiftedWedge_real]
  exact (translationBlockSplit hij).dualInclusion_lie _ ⟨diagonal_rows a i,diagonal_rows a j⟩ _ _
    (diagonal_block a i) (diagonal_block a j) (trace_blocks hij hc a) c y

/-- On the summand of bidegree `(p,q)` the first block measures the trace
shift on that block minus the first exterior degree. -/
theorem dualExterior_grade (hB : B.length = 2) (hij : i < j) (p q : ℕ) (c : ℂ)
    (y : dualWedge (B.size i) p ⊗[ℂ] dualWedge (B.size j) q) :
    (shiftedWedgePair N (p+q) c).lieAction (realBlockDirection (realFirstProjector B))
      ((translationBlockSplit hij).dualInclusion p q y) = ((B.size i : ℂ) * c - p) • ((translationBlockSplit hij).dualInclusion p q y) := by
  have h := dualExterior_diagonal hij (fun k => by omega) p q c (realFirstProjector B) y
  rw [diagonalPart_projector,diag_projector,diag_projector,shiftedWedge_scalar,
    shiftedWedge_scalar,ite_eq_left (show i.val = 0 by omega),ite_eq_right (show j.val ≠ 0 by omega),
    Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,zero_smul] at h
  rw [← h]
  clear h
  induction y using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add,hx,hz,smul_add]
  | tmul x z => simp only [leviTensorSum_tmul,LinearMap.smul_apply,Module.End.one_apply,
      LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero,← TensorProduct.smul_tmul',map_smul]

theorem dualExterior_embedding (hB : B.length = 2) (hij : i < j) (p q : ℕ) (c : ℂ)
    (hp : (B.size i : ℂ) * c = p) :
    RealTranslationCoefficientEmbedding (B := B) (p := i) (q := j)
      (shiftedWedgePair _ p c) (shiftedWedgePair _ q c) (shiftedWedgePair _ (p+q) c) := by
  refine ⟨(translationBlockSplit hij).dualInclusion p q,(translationBlockSplit hij).dualInclusion_injective,?_,dualExterior_compact hij p q c,
    dualExterior_diagonal hij (fun k => by omega) p q c⟩
  intro y
  rw [dualExterior_grade hB hij,hp,sub_self,zero_smul]

/-- Block embeddings with matching first degree give a subquotient of the
normalized induced tensor with a single shifted dual exterior power. -/
def RealDualExteriorLevi : Prop :=
  ∀ {N : ℕ} {B : BlockShape N} {i j : Fin B.length} (π π' : Blocks ℝ B) (s : Fin B.length → ℂ)
    (p q : ℕ) (c : ℂ), B.length = 2 → i < j → (B.size i : ℂ) * c = p →
    RealBlockTensorEmbedding (π i) (π' i) (shiftedWedgePair _ p c) →
    RealBlockTensorEmbedding (π j) (π' j) (shiftedWedgePair _ q c) →
    (realInducedPairModule π' s).OccursAsSubquotient
      (realInducedTensorModule π s (shiftedWedgePair N (p+q) c))

theorem realDualExteriorLevi : RealDualExteriorLevi := by
  intro N B i j π π' s p q c hB hij hp hi hj
  let _ := (realShiftedWedgeModule N (p+q) c).1
  exact realInducedBlockTranslation (p := i) (q := j) π π' s _ _ _ hB hij.ne
    (fun k => by omega) hi hj (dualExterior_embedding hB hij p q c hp)

#check RealDualExteriorLevi
end Langlands.NormalizedIntertwining.Archimedean
