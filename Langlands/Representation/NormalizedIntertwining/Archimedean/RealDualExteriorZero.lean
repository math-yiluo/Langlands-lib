import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorOffset
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorProjection

/-! # Translation on one block in either order -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor HighestStep TranslationSplit
open Langlands.Archimedean.JacquetTranslation
open scoped TensorProduct Matrix
open private wedge_compact from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorLevi
open private pullDerivative from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorDerivative
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (b : Block ℝ n) (c : ℂ)
local notation "E" => shiftedWedgePair n 0 c

private theorem zero_compact (k : unitaryCompact ℝ n) (y : dualWedge n 0) :
    (E).groupAction (realCompactMap n k) y = y := by
  rw [wedge_compact,dualPull]
  have hm (f : Module.End ℂ (Fin n → ℂ)) : exteriorPower.map 0 f = LinearMap.id := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change exteriorPower.map 0 f (exteriorPower.ιMulti ℂ 0 v) = exteriorPower.ιMulti ℂ 0 v
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    exact Subsingleton.elim _ _
  rw [hm]
  rfl

private theorem zero_lie (a : Matrix (Fin n) (Fin n) ℝ) (y : dualWedge n 0) :
    (E).lieAction (realBlockDirection a) y = ((a.trace : ℂ) * c) • y := by
  have hz (f : Module.End ℂ (Fin n → ℂ)) : exteriorPowerDerivation 0 f = 0 := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp [exteriorPowerDerivation_apply_ιMulti]
  have ht : (a.map Complex.ofReal).trace = (a.trace : ℂ) := by simp [Matrix.trace]
  rw [shiftedWedge_real, shiftedLie, pullDerivative, hz, ht]
  ext z
  simp [LinearMap.dualMap_apply]

private def zeroLine (n : ℕ) : ℂ ≃ₗ[ℂ] dualWedge n 0 := by
  letI : Unique (JacquetTranslation.Sub n 0) :=
    { default := ⟨∅, rfl⟩, uniq := fun S => Subtype.ext (Finset.card_eq_zero.mp S.property) }
  exact (Module.Basis.singleton (JacquetTranslation.Sub n 0) ℂ).equiv (dualBasis n 0) (Equiv.refl _)

/-- On the unchanged block the degree-zero embedding is onto, intertwines
compact actions, and accounts for the entire difference of outer exponents. -/
def RealDualExteriorZero : Prop :=
  ∃ g : b.KFinite →ₗ[ℂ] ↥b.KFinite ⊗[ℂ] (E).Space, Function.Bijective g ∧
    (∀ (k : unitaryCompact ℝ n) v,
      g (b.gkRep (unitaryCompactMatrix ℝ n k) v) =
        TensorProduct.map (b.gkRep (unitaryCompactMatrix ℝ n k)) ((E).groupAction (realCompactMap n k)) (g v)) ∧
    (∀ (a : Matrix (Fin n) (Fin n) ℝ) v, g (offsetAction b c a v) =
      leviTensorSum (b.gkLie (1 ⊗ₜ[ℝ] a)) ((E).lieAction (realBlockDirection a)) (g v))

theorem realDualExteriorZero : RealDualExteriorZero b c := by
  let g := (TensorProduct.rid ℂ ↥b.KFinite).symm.trans
    (TensorProduct.congr (LinearEquiv.refl ℂ ↥b.KFinite) (zeroLine n))
  have hg (v) : g.toLinearMap v = v ⊗ₜ[ℂ] zeroLine n 1 := rfl
  refine ⟨g.toLinearMap, g.bijective, ?_, ?_⟩
  · intro k v
    rw [hg, hg, TensorProduct.map_tmul, zero_compact]
  · intro a v
    rw [hg, hg, leviTensorSum_tmul, zero_lie, offsetAction, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, TensorProduct.add_tmul,
      TensorProduct.smul_tmul]

#check RealDualExteriorZero

theorem offsetBlockEmbedding_unchanged : OffsetBlockEmbedding b b c E := by
  obtain ⟨g,hg,hk,hl⟩ := realDualExteriorZero b c
  exact ⟨g,hg.1,hk,hl⟩

/-- Shift a single block by exterior translation, with the compensating outer
exponent on the other block. The translated block may come first or last. -/
def RealDualExteriorOccurrence : Prop :=
  ∀ {N : ℕ} {B : BlockShape N} {i j : Fin B.length} (π J : Blocks ℝ B) (s x : Fin B.length → ℂ)
    (p : ℕ) (c : ℂ) (a : Fin (B.size i) → ℂ), B.length = 2 → i ≠ j →
    s i = x i → x j - s j = c → π j = J j →
    RealSegmentCentralProjection (dualExteriorCharacter a) (realBlockPairModule (J i))
      (dualExteriorTensor (π i) p c) →
    (realInducedPairModule J x).OccursAsSubquotient
      (realInducedTensorModule π s (shiftedWedgePair N p c))

theorem realDualExteriorOccurrence : RealDualExteriorOccurrence := by
  intro N B i j π J s x p c a hB hij hi hj he hp
  have hl : OffsetBlockEmbedding (π i) (J i) (x i - s i) (shiftedWedgePair _ p c) := by
    rw [hi, sub_self]
    exact offsetBlockEmbedding_zero (realBlockTensorEmbedding_of_projection _ _ _ hp)
  have hr : OffsetBlockEmbedding (π j) (J j) (x j - s j) (shiftedWedgePair _ 0 c) := by
    rw [he, hj]
    exact offsetBlockEmbedding_unchanged _ _
  rcases lt_or_gt_of_ne hij with h | h
  · exact realDualExteriorOffset π J s x p 0 c hB h hl hr
  · have ht := realDualExteriorOffset π J s x 0 p c hB h hr hl
    rw [zero_add] at ht
    exact ht

#check RealDualExteriorOccurrence
end Langlands.NormalizedIntertwining.Archimedean
