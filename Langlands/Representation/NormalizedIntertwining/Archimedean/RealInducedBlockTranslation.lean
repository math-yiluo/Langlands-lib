import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviTensorInjection
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviPairEquiv

/-! # From block translations to a real induced subquotient -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open scoped TensorProduct
open private leviDerivative_diagonalPart from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedGrading
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The embedding version of translation for an individual real block. -/
def RealBlockTensorEmbedding {m : ℕ} (b b' : Block ℝ m)
    (E : ModuleRep.{0,0,0} (glReal m).harishChandraPair) : Prop :=
  ∃ i : b'.KFinite →ₗ[ℂ] ↥b.KFinite ⊗[ℂ] E.Space, Function.Injective i ∧
    (∀ (k : unitaryCompact ℝ m) v,
      i (b'.gkRep (unitaryCompactMatrix ℝ m k) v) =
        TensorProduct.map (b.gkRep (unitaryCompactMatrix ℝ m k)) (E.groupAction (realCompactMap m k)) (i v)) ∧
    (∀ (a : Matrix (Fin m) (Fin m) ℝ) v, i (b'.gkLie (1 ⊗ₜ[ℝ] a) v) =
      leviTensorSum (b.gkLie (1 ⊗ₜ[ℝ] a)) (E.lieAction (realBlockDirection a)) (i v))

variable {N : ℕ} {B : BlockShape N} {p q : Fin B.length}
  (π π' : Blocks ℝ B) (s : Fin B.length → ℂ)
  (E : ModuleRep.{0,0,0} (glReal (B.size p)).harishChandraPair)
  (H : ModuleRep.{0,0,0} (glReal (B.size q)).harishChandraPair)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

/-- Projection from the compact Levi to the compact subgroup of a block. -/
def realCompactBlock (u : leviCompact ℝ B) (j : Fin B.length) : unitaryCompact ℝ (B.size j) :=
  ⟨u.val j, mem_unitaryCompact_of_mem_leviCompact u.property j⟩

/-- A degree-zero inclusion of the two translating coefficients in the ambient one. -/
def RealTranslationCoefficientEmbedding : Prop :=
  ∃ k : E.Space ⊗[ℂ] H.Space →ₗ[ℂ] F.Space, Function.Injective k ∧
    (∀ y, F.lieAction (realBlockDirection (realFirstProjector B)) (k y) = 0) ∧
    (∀ (u : leviCompact ℝ B) y, k (TensorProduct.map
      (E.groupAction (realCompactMap _ (realCompactBlock u p)))
      (H.groupAction (realCompactMap _ (realCompactBlock u q))) y) =
        F.groupAction (realCompactLeviMap B u) (k y)) ∧
    (∀ (a : Mat) y, k (leviTensorSum (E.lieAction (realBlockDirection (diagBlock B a p)))
      (H.lieAction (realBlockDirection (diagBlock B a q))) y) =
        F.lieAction (realBlockDirection (realDiagonalPart B a)) (k y))

variable (hpq : p ≠ q) (hc : ∀ j, j = p ∨ j = q)
local notation "T" => realLeviPairEquiv π hpq hc

private def traceShift (a : Mat) : ℂ :=
  ∑ j, ((diagBlock B a j).trace : ℂ) * (s j + (blockHalfExponent B.size j : ℂ))

private theorem transport_sum {I V W X : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    {r t : I} (hne : r ≠ t) (hall : ∀ j, j = r ∨ j = t) (e : X ≃ₗ[ℂ] V ⊗[ℂ] W)
    (A : I → Module.End ℂ X) (L : Module.End ℂ V) (R : Module.End ℂ W)
    (hl : ∀ x, e (A r x) = LinearMap.rTensor W L (e x))
    (hr : ∀ x, e (A t x) = LinearMap.lTensor V R (e x)) (z : ℂ) (x : X) :
    e ((z • (LinearMap.id : Module.End ℂ X) + ∑ j, A j) x) = z • e x + leviTensorSum L R (e x) := by
  have huniv : (Finset.univ : Finset I) = {r,t} := by
    ext j
    simp [hall j]
  rw [huniv, Finset.sum_pair hne, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.add_apply, map_add, map_smul, map_add, hl, hr]
  rfl

set_option maxHeartbeats 1500000 in
private theorem pair_derivative (a : Mat) (x : kFiniteLeviProduct π) :
    T (realLeviDerivative π s a x) = traceShift (B := B) s a • T x + leviTensorSum
      ((π p).gkLie (1 ⊗ₜ[ℝ] diagBlock B a p)) ((π q).gkLie (1 ⊗ₜ[ℝ] diagBlock B a q)) (T x) := by
  obtain ⟨_, hl, hr⟩ := realLeviPairEquiv_actions π hpq hc
  exact transport_sum hpq hc T (fun j => realLeviFactor π j (diagBlock B a j)) _ _
    (hl (diagBlock B a p)) (hr (diagBlock B a q)) (traceShift (B := B) s a) x

/-- Two translated block embeddings and a degree-zero coefficient inclusion
produce a subquotient of normalized induction tensored with the ambient coefficient. -/
def RealInducedBlockTranslationStatement [FiniteDimensional ℂ F.Space] : Prop :=
  B.length = 2 → p ≠ q → (∀ j, j = p ∨ j = q) →
  RealBlockTensorEmbedding (π p) (π' p) E → RealBlockTensorEmbedding (π q) (π' q) H →
  RealTranslationCoefficientEmbedding (B := B) (p := p) (q := q) E H F →
  (realInducedPairModule π' s).OccursAsSubquotient (realInducedTensorModule π s F)

set_option maxHeartbeats 2000000 in
theorem realInducedBlockTranslation [FiniteDimensional ℂ F.Space] :
    RealInducedBlockTranslationStatement (p := p) (q := q) π π' s E H F := by
  rintro hB hne hall ⟨i, hi, hiK, hiL⟩ ⟨j, hj, hjK, hjL⟩ ⟨k, hk, hd, hkK, hkL⟩
  let e := realLeviPairEquiv π hne hall
  let e' := realLeviPairEquiv π' hne hall
  let f := realLeviTensorInjection e e' i j k
  refine realInducedGrading π π' s s F f hB (realLeviTensorInjection_injective e e' i j k hi hj hk) ?_ ?_ ?_
  · exact realLeviTensorInjection_degree e e' i j k _ hd
  · intro u y
    exact realLeviTensorInjection_compact e e' i j k _ _ _ _ _ _ _ _ _
      ((realLeviPairEquiv_actions π hne hall).1 u) ((realLeviPairEquiv_actions π' hne hall).1 u)
      (hiK (realCompactBlock u p)) (hjK (realCompactBlock u q)) (hkK u) y
  · intro a y
    rw [realTensorCoefficientDerivative, leviDerivative_diagonalPart]
    exact (realLeviTensorInjection_lie e e' i j k
      ((π p).gkLie (1 ⊗ₜ[ℝ] diagBlock B a p)) ((π q).gkLie (1 ⊗ₜ[ℝ] diagBlock B a q))
      (E.lieAction (realBlockDirection (diagBlock B a p))) (H.lieAction (realBlockDirection (diagBlock B a q)))
      ((π' p).gkLie (1 ⊗ₜ[ℝ] diagBlock B a p)) ((π' q).gkLie (1 ⊗ₜ[ℝ] diagBlock B a q))
      (realLeviDerivative π s a) (realLeviDerivative π' s a)
      (F.lieAction (realBlockDirection (realDiagonalPart B a))) (traceShift (B := B) s a)
      (pair_derivative π s hne hall a) (pair_derivative π' s hne hall a)
      (hiL (diagBlock B a p)) (hjL (diagBlock B a q)) (hkL a) y).symm

#check RealInducedBlockTranslationStatement
end Langlands.NormalizedIntertwining.Archimedean
