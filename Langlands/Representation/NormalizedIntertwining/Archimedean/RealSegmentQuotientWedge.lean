import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDecreasingFunctional
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleBlockEmbedding
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Exterior translation of a segment quotient of rank-two real discrete series -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.LocalFactor.Archimedean LeviTensor RealComplexTwist
open Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open GramFormula (realPositionExponent)
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem position_ascending (d : ComplexCharacterData) (r : ℕ) (a : ℂ)
    (i : ℕ) (hi : i < 2*r) :
    realPositionExponent (realTwistedList (fun _ : Fin r => .induced d) (fun j => a + j.val)) i =
      (if i % 2 = 0 then d.exponent + a + (d.weight.natAbs : ℂ) / 2
        else d.exponent + a - (d.weight.natAbs : ℂ) / 2) + ((i / 2 : ℕ) : ℂ) := by
  induction r generalizing a i with
  | zero => omega
  | succ r ih =>
    rw [realTwistedList,List.ofFn_succ]
    have he : (fun j : Fin r => realBlockComplexTwist (a + (j.succ.val : ℂ)) (.induced d)) =
        fun j : Fin r => realBlockComplexTwist (a + 1 + (j.val : ℂ)) (.induced d) := by
      funext j
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    rw [he]
    match i with
    | 0 =>
      simp only [Fin.val_zero,Nat.cast_zero,add_zero,realBlockComplexTwist,realPositionExponent]
      change d.exponent + a + (d.weight.natAbs : ℂ) / 2 = _
      norm_num
    | 1 =>
      simp only [Fin.val_zero,Nat.cast_zero,add_zero,realBlockComplexTwist,realPositionExponent]
      change d.exponent + a - (d.weight.natAbs : ℂ) / 2 = _
      norm_num
    | i+2 =>
      rw [realBlockComplexTwist,realPositionExponent]
      have h := ih (a+1) i (by omega)
      unfold realTwistedList at h
      rw [h,show (i+2) % 2 = i % 2 by omega,show (i+2) / 2 = i / 2 + 1 by omega]
      push_cast
      split <;> ring

variable {n k r : ℕ} {δ : Block ℝ 2} {d : ComplexCharacterData} {J : Block ℝ n}
  {a : ℝ} {hn : (k+1)*2 = n}

/-- The starting normalized functional on any rank-two discrete segment quotient. -/
theorem segmentQuotient_functional (hδ : δ.IsIrreducibleAdmissible)
    (hds : ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t)
    (hd : IsRealLanglandsParameter δ [.induced d]) (hw : 0 < d.weight)
    (hj : IsSegmentQuotient J δ k (by decide) hn a) :
    NormalizedFunctional (realBlockPairModule J).lieAction
      (interleaved n (d.exponent + a + d.weight / 2) (d.exponent + a - d.weight / 2)) := by
  let B := repeatedShape k 2 (by decide) hn
  let D : Blocks ℝ B := fun _ => δ
  let s : Fin B.length → ℂ := fun i => ((a + k - (i : ℕ) : ℝ) : ℂ)
  have hs : Antitone fun i => (s i).re := by
    intro i j hij
    simp only [s,Complex.ofReal_re]
    exact sub_le_sub_left (Nat.cast_le.mpr (show i.val ≤ j.val from hij)) _
  obtain ⟨hi,q,hq,sq⟩ := hj
  have hq' : (realInducedPairModule D s).Intertwines (realBlockPairModule J) q := by
    obtain ⟨hk,hl⟩ := mem_coefficientIntertwiners.mp hq
    exact ⟨fun _ _ => hk _ _,fun _ _ => hl _ _⟩
  have h := realDecreasingFunctional n B D s (fun _ => .induced d) (realBlockPairModule J) q
    (fun _ => ⟨hδ,hds⟩) (fun _ => hd) hs hq' sq hi.1.1
  have he : permutedParameter Fin.revPerm s = (fun i : Fin (k+1) => (a : ℂ) + i.val) := by
    funext i
    have hlen : (permutedShape B Fin.revPerm).length = k+1 := rfl
    change ((a + k - ((Fin.rev i).val : ℝ) : ℝ) : ℂ) = _
    rw [show (Fin.rev i).val = k - i.val by rw [Fin.val_rev]; omega]
    rw [Nat.cast_sub (by omega : i.val ≤ k)]
    push_cast
    ring
  have hcast : (d.weight.natAbs : ℂ) = d.weight := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hw]
  rw [he] at h
  have hpos : (fun i : Fin n => realPositionExponent
      (realTwistedList (fun _ : Fin (k+1) => .induced d) (fun j => (a : ℂ) + j.val)) i) =
      interleaved n (d.exponent + a + d.weight / 2) (d.exponent + a - d.weight / 2) := by
    funext i
    rw [position_ascending d _ _ _ (by omega),hcast]
    rfl
  rw [← hpos]
  exact h

/-- A realization of the twisted dual exterior action in matrix coordinates. -/
def IsShiftedWedge (F : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (r : ℕ) (c : ℂ) : Prop :=
  ∃ e : F.Space ≃ₗ[ℂ] Module.Dual ℂ (Wedge n r),
    ∀ i j x, e (realUnits F.lieAction i j x) = shiftedWedge n r c i j (e x)

theorem IsShiftedWedge.translate {X F : ModuleRep.{0,0,0} (glReal n).harishChandraPair}
    {c u v : ℂ} (hf : IsShiftedWedge F r c) (hn : n = 2*r) (huv : v.re < u.re)
    (hx : NormalizedFunctional X.lieAction (interleaved n u v)) :
    NormalizedFunctional (X.tensorProduct F (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)).lieAction
      (interleaved n (u - 1 + c) (v + c)) := by
  obtain ⟨e,he⟩ := hf
  refine hx.interleaved_shift hn huv c (e.toLinearMap.lTensor X.Space)
    (LinearMap.lTensor_surjective _ e.surjective) ?_
  intro i j z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change e.toLinearMap.lTensor X.Space (realUnits X.lieAction i j x ⊗ₜ[ℂ] y +
      x ⊗ₜ[ℂ] realUnits F.lieAction i j y) = _
    rw [map_add,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,
      tensorAction_tmul,LinearEquiv.coe_coe,he]

/-- Central support of a real segment quotient after a single exterior translation. -/
def RealSegmentQuotientWedge : Prop :=
  ∀ (n k : ℕ) (δ : Block ℝ 2) (d : ComplexCharacterData) (J : Block ℝ n) (a : ℝ)
    (hn : (k+1)*2 = n), δ.IsIrreducibleAdmissible →
    (∃ t, IsDiscreteSeriesBlock realParameterSystem δ t) →
    IsRealLanglandsParameter δ [.induced d] → 0 < d.weight →
    IsSegmentQuotient J δ k (by decide) hn a →
    ∀ (c : ℂ) (F : ModuleRep.{0,0,0} (glReal n).harishChandraPair),
    IsShiftedWedge F (k+1) c →
    let X := realBlockPairModule J
    let H := X.tensorProduct F (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)
    let u := d.exponent + a + d.weight / 2
    let v := d.exponent + a - d.weight / 2
    ∀ (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
      (z : (glReal n).envelopingCenter),
      realPairedNormalizedCharacter σ hσ (interleaved n (u - 1 + c) (v + c)) z = 1 →
      ∃ x, lift ℂ H.lieAction z.val x ≠ 0

theorem realSegmentQuotientWedge : RealSegmentQuotientWedge := by
  intro n k δ d J a hn hδ hds hd hw hj c F hf X H u v σ hσ z hz
  have huv : v.re < u.re := by
    have h : (0 : ℝ) < d.weight := by exact_mod_cast hw
    simp [u,v]
    linarith
  exact (hf.translate (X := X) (by omega) huv
    (segmentQuotient_functional hδ hds hd hw hj)).support σ hσ z hz

#check RealSegmentQuotientWedge
end Langlands.NormalizedIntertwining.Archimedean.HighestStep
