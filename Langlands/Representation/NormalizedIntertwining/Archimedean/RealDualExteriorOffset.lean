import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorGrading
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorLevi

/-! # Translation of a real two-block induction with different outer exponents -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor TranslationSplit HighestStep
open scoped TensorProduct
open private leviDerivative_diagonalPart from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedGrading
open private traceShift pair_derivative from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedBlockTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem injection_scalar {V W E H V' W' X X' F : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    [AddCommGroup F] [Module ℂ F]
    (e : X ≃ₗ[ℂ] V ⊗[ℂ] W) (e' : X' ≃ₗ[ℂ] V' ⊗[ℂ] W')
    (i : V' →ₗ[ℂ] V ⊗[ℂ] E) (j : W' →ₗ[ℂ] W ⊗[ℂ] H) (k : E ⊗[ℂ] H →ₗ[ℂ] F)
    (D : Module.End ℂ F) (t : ℂ) (hd : ∀ y, D (k y) = t • k y) (x : X') :
    LinearMap.lTensor X D (realLeviTensorInjection e e' i j k x) = t • realLeviTensorInjection e e' i j k x := by
  suffices ∀ z, LinearMap.lTensor X D (TensorProduct.map e.symm.toLinearMap k z) =
      t • TensorProduct.map e.symm.toLinearMap k z from this _
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul v w => rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, hd, TensorProduct.tmul_smul]
  | add v w hv hw => rw [map_add, map_add, hv, hw, smul_add]

private theorem shift_tensor {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (a b : ℂ) (x : V ⊗[ℂ] W) :
    leviTensorSum (A + a • 1) (B + b • 1) x = (a+b) • x + leviTensorSum A B x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add, add_add_add_comm]
  | tmul x y =>
    simp only [leviTensorSum_tmul, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul', add_smul]
    abel

/-- The Lie action on the block, including a shift of its outer exponent. -/
def offsetAction {m : ℕ} (b : Block ℝ m) (u : ℂ) (a : Matrix (Fin m) (Fin m) ℝ) : Module.End ℂ ↥b.KFinite :=
  b.gkLie (1 ⊗ₜ[ℝ] a) + ((a.trace : ℂ) * u) • 1

/-- A block embedding whose source carries an extra trace character. -/
def OffsetBlockEmbedding {m : ℕ} (b b' : Block ℝ m) (u : ℂ)
    (E : ModuleRep.{0,0,0} (glReal m).harishChandraPair) : Prop :=
  ∃ i : b'.KFinite →ₗ[ℂ] ↥b.KFinite ⊗[ℂ] E.Space, Function.Injective i ∧
    (∀ (k : unitaryCompact ℝ m) v,
      i (b'.gkRep (unitaryCompactMatrix ℝ m k) v) =
        TensorProduct.map (b.gkRep (unitaryCompactMatrix ℝ m k)) (E.groupAction (realCompactMap m k)) (i v)) ∧
    (∀ (a : Matrix (Fin m) (Fin m) ℝ) v, i (offsetAction b' u a v) =
      leviTensorSum (b.gkLie (1 ⊗ₜ[ℝ] a)) (E.lieAction (realBlockDirection a)) (i v))
#check OffsetBlockEmbedding

theorem offsetBlockEmbedding_zero {m : ℕ} {b b' : Block ℝ m}
    {E : ModuleRep.{0,0,0} (glReal m).harishChandraPair} (h : RealBlockTensorEmbedding b b' E) :
    OffsetBlockEmbedding b b' 0 E := by
  simpa [OffsetBlockEmbedding, offsetAction, RealBlockTensorEmbedding] using h

variable {N : ℕ} {B : BlockShape N} {i j : Fin B.length}
  (π J : Blocks ℝ B) (s x : Fin B.length → ℂ)
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

private theorem offset_derivative (hij : i ≠ j) (hc : ∀ k, k = i ∨ k = j) (a : Mat)
    (y : kFiniteLeviProduct J) :
    realLeviPairEquiv J hij hc (realLeviDerivative J x a y) =
      traceShift (B := B) s a • realLeviPairEquiv J hij hc y + leviTensorSum
        (offsetAction (J i) (x i - s i) (diagBlock B a i))
        (offsetAction (J j) (x j - s j) (diagBlock B a j)) (realLeviPairEquiv J hij hc y) := by
  have hu : (Finset.univ : Finset (Fin B.length)) = {i,j} := by ext k; simp [hc k]
  rw [pair_derivative, offsetAction, offsetAction, shift_tensor, ← add_assoc, ← add_smul]
  congr 2
  change (∑ l, ((diagBlock B a l).trace : ℂ) * (x l + (blockHalfExponent B.size l : ℂ))) =
    (∑ l, ((diagBlock B a l).trace : ℂ) * (s l + (blockHalfExponent B.size l : ℂ))) + _
  rw [hu, Finset.sum_pair hij, Finset.sum_pair hij]
  ring

/-- The two exterior degrees can be arbitrary, and the offsets account for all
changes of the outer exponents in the two block embeddings. -/
def RealDualExteriorOffset : Prop :=
  ∀ {N : ℕ} {B : BlockShape N} {i j : Fin B.length} (π J : Blocks ℝ B) (s x : Fin B.length → ℂ)
    (p q : ℕ) (c : ℂ), B.length = 2 → i < j →
    OffsetBlockEmbedding (π i) (J i) (x i - s i) (shiftedWedgePair _ p c) →
    OffsetBlockEmbedding (π j) (J j) (x j - s j) (shiftedWedgePair _ q c) →
    (realInducedPairModule J x).OccursAsSubquotient
      (realInducedTensorModule π s (shiftedWedgePair N (p+q) c))

theorem realDualExteriorOffset : RealDualExteriorOffset := by
  rintro N B i j π J s x p q c hB hij ⟨f,hf,hfK,hfL⟩ ⟨g,hg,hgK,hgL⟩
  have hc : ∀ k, k = i ∨ k = j := fun k => by omega
  let _ := (realShiftedWedgeModule N (p+q) c).1
  let e := realLeviPairEquiv π hij.ne hc
  let e' := realLeviPairEquiv J hij.ne hc
  let k := (translationBlockSplit hij).dualInclusion p q
  let F := shiftedWedgePair N (p+q) c
  refine realDualExteriorGrading π J s x F (realLeviTensorInjection e e' f g k)
    ((B.size i : ℂ) * c - p) hB (realLeviTensorInjection_injective e e' f g k hf hg
      (translationBlockSplit hij).dualInclusion_injective) ?_ ?_ ?_
  · exact injection_scalar e e' f g k _ _ (dualExterior_grade hB hij p q c)
  · intro u y
    exact realLeviTensorInjection_compact e e' f g k _ _ _ _ _ _ _ _ _
      ((realLeviPairEquiv_actions π hij.ne hc).1 u) ((realLeviPairEquiv_actions J hij.ne hc).1 u)
      (hfK (realCompactBlock u i)) (hgK (realCompactBlock u j)) (dualExterior_compact hij p q c u) y
  · intro a y
    rw [realTensorCoefficientDerivative, leviDerivative_diagonalPart]
    exact (realLeviTensorInjection_lie e e' f g k
      ((π i).gkLie (1 ⊗ₜ[ℝ] diagBlock B a i)) ((π j).gkLie (1 ⊗ₜ[ℝ] diagBlock B a j))
      ((shiftedWedgePair _ p c).lieAction (realBlockDirection (diagBlock B a i)))
      ((shiftedWedgePair _ q c).lieAction (realBlockDirection (diagBlock B a j)))
      (offsetAction (J i) (x i - s i) (diagBlock B a i)) (offsetAction (J j) (x j - s j) (diagBlock B a j))
      (realLeviDerivative π s a) (realLeviDerivative J x a)
      (F.lieAction (realBlockDirection (realDiagonalPart B a))) (traceShift (B := B) s a)
      (pair_derivative π s hij.ne hc a) (offset_derivative J s x hij.ne hc a)
      (hfL (diagBlock B a i)) (hgL (diagBlock B a j)) (dualExterior_diagonal hij hc p q c a) y).symm

#check RealDualExteriorOffset
end Langlands.NormalizedIntertwining.Archimedean
