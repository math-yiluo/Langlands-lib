import Langlands.Stabilization.Local.FiniteDescent
import Langlands.Stabilization.Local.OrbitalExtensionProof

/-! # Evaluation and Weyl summation of the regular finite-place terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.FiniteDescent

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family
open Langlands.Stabilization.Descent
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

private theorem count (w : LeviWeylOrbit) :
    (w.denominator : ℂ) * w.N.index * Nat.card w.H = Nat.card w.G := by
  have h : w.denominator * w.N.index * Nat.card w.H = Nat.card w.G := by
    rw [LeviWeylOrbit.denominator, Subgroup.relIndex_mul_index w.le, Subgroup.index_mul_card]
  exact_mod_cast h

private theorem orbit (w : LeviWeylOrbit) :
    scalar w ≠ 0 ∧ ∀ x : ℂ, w.total (fun _ => -x) = scalar w * x := by
  have hG : (Nat.card w.G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hd : (w.denominator : ℂ) ≠ 0 := by
    intro hz
    apply hG
    rw [← count w, hz, zero_mul, zero_mul]
  refine ⟨neg_ne_zero.mpr (inv_ne_zero hd), ?_⟩
  intro x
  let _ := Fintype.ofFinite w.Levis
  have hn : Fintype.card w.Levis = w.N.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [LeviWeylOrbit.total, finsum_eq_sum_of_fintype, Finset.sum_const,
    Finset.card_univ, hn, nsmul_eq_mul, scalar]
  apply mul_left_cancel₀ hd
  calc
    _ = ((w.denominator : ℂ) * w.N.index * Nat.card w.H) / Nat.card w.G * -x := by ring
    _ = _ := by rw [count w, div_self hG, one_mul, ← mul_assoc, mul_neg, mul_inv_cancel₀ hd,
      neg_mul, one_mul]

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

private theorem agreed (d : Row S) (f : S.Test) (k : ↥V)
    (h : Agrees (d.C k) (f k).val) : d.term f k = 0 := by
  rw [Row.term, Row.difference, h (d.p k), sub_self, zero_mul]

private theorem eliminate (f : S.Test) {i j : ↥V} (hij : i ≠ j)
    (hi : CuspidalAt S f i) (hj : CuspidalAt S f j)
    (d : Row S) (hd : d.discarded f i j) (k : ↥V) : d.term f k = 0 := by
  rcases hd with ⟨hm, hn⟩ | h
  · have ex : ∃ u : ↥V, u ≠ k ∧ d.ordinary f u = 0 := by
      by_cases he : i = k
      · refine ⟨j, he ▸ hij.symm, ?_⟩
        rw [Row.ordinary, hj (d.B j) hn, map_zero]
      · refine ⟨i, he, ?_⟩
        rw [Row.ordinary, hi (d.B i) hm, map_zero]
    obtain ⟨u, hu, h0⟩ := ex
    rw [Row.term, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩) h0,
      mul_zero]
  · exact agreed d f k (h k)

private theorem evaluate (d : Class S)
    (u : ∀ i, (sourceChart (S.A i).levi.X).almost.Q) :
    d.orbital (PiTensorProduct.tprod ℂ u) =
      ∏ i, (sourceChart (S.A i).levi.X).almost.eval (d.p i).val (u i) := by
  rw [Class.orbital, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

private theorem selected (h : Realized S) (f : S.Test) (d : Class S) (i : ↥V) :
    d.row.term f i = -d.orbital (S.h i (PiTensorProduct.tprod ℂ f)) := by
  obtain ⟨Y, t, A, θ, hr⟩ := h i
  have hneg : d.row.difference f i =
      -(sourceChart (S.A i).levi.X).almost.eval (d.p i).val
        (Twisted.epsilon (S.C i) (S.B i) (f i)) := by
    have he := hr.1 (f i) (d.p i).val (d.p i).property
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg he.symm)
  rw [Row.term, hneg, Family.h, PiTensorProduct.map_tprod, evaluate,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, neg_mul]
  apply congrArg Neg.neg
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  exact (OrbitalChart.eval_ofCompact (sourceChart (S.A j).levi.X) (d.p j).val
    ((S.A j).L.constant S.laws (f j).val)).symm

private theorem restricted (h : Realized S) (f : S.Test) (U : Finset ↥V)
    (hu : ∀ i ∉ U, Agrees (S.C i) (f i).val) (d : Class S) :
    ∑ i ∈ U, d.row.term f i = -d.orbital (S.total (PiTensorProduct.tprod ℂ f)) := by
  rw [Finset.sum_subset (Finset.subset_univ U) (fun i _ hi => agreed d.row f i (hu i hi)),
    Family.total, LinearMap.sum_apply, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => selected h f d i

/-- Regular finite-place descent in MW X.7.2 (2), with coefficient `-[N : H]⁻¹`
for a value constant on the Levi orbit. -/
theorem finiteDescent : Statement := by
  intro F _ _ G M _ _ _ _ D E R V S h f hf
  obtain ⟨i, j, hij, hi, hj⟩ := hf.2
  refine ⟨⟨i, j, hij, hi, hj, eliminate f hij hi hj⟩, selected h f, ?_⟩
  intro U hu w
  refine ⟨(orbit w).1, ?_⟩
  intro J T d b
  rw [← (orbit w).2, ← Finset.sum_neg_distrib]
  apply congrArg w.total
  funext _
  apply Finset.sum_congr rfl
  intro k _
  rw [restricted h f U hu (d k), mul_neg]

end Langlands.Stabilization.Local.FiniteDescent
