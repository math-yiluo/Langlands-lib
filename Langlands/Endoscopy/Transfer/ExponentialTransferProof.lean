import Langlands.Endoscopy.Transfer.ExponentialTransfer

/-! # Proof of ordinary transfer at the identity from Lie algebra transfer

One scalar relates the group and Lie coefficients on the whole neighborhood.
The source test is pulled back to the Lie algebra, transferred there and lifted
to the auxiliary target; the scaled lift gives `Descent.AtIdentity`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open SimultaneousTransfer Weighted Weighted.RationalLie
open scoped SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie Weighted.RationalLie
attribute [local instance] actualDescentLieTop
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {ψ : UnitaryAdditiveCharacter F} {A : LocalMatching X Y}
  {D : LieKernel.OrdinaryData X.G Y.H} {P : LieKernel.Kernel X.G ψ}
  {Q : LieKernel.Kernel Y.H ψ} {L : Chart X.α} {M : Chart Y.θ} {B : Lift Y.S M}

namespace Neighborhood
variable (C : Neighborhood A D P Q L M B)

/-- A single scalar relates the group and Lie coefficients of every entry in the
neighborhood. It is arbitrary when every matching fibre is empty. -/
private theorem constant (rel : C.Relative) :
    ∃ c : ℂ, ∀ (p : C.Index) (i : Fin (C.data p).R.n), C.group p i = c * C.lie p i := by
  classical
  by_cases h : ∃ q : C.Index, Nonempty (Fin (C.data q).R.n)
  · obtain ⟨q,⟨j⟩⟩ := h
    have nz : C.lie q j ≠ 0 := by
      have hΔ := (D.support _ _).mpr ((C.data q).R.reps.mem j)
      exact div_ne_zero (mul_ne_zero hΔ (Complex.ofReal_ne_zero.mpr ((C.data q).src_det j)))
        (Complex.ofReal_ne_zero.mpr (C.data q).nonzero)
    refine ⟨C.group q j / C.lie q j, fun p i => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff nz, rel p q i j]
  · exact ⟨1,fun p i => (h ⟨p,⟨i⟩⟩).elim⟩

/-- The stable orbital integral is linear in the test. -/
private theorem stable_smul (p : SimultaneousTransfer.Regular Y.φ) (g : Y.tests.Test) (c : ℂ) :
    Descent.stable Y p (c • g) = c * Descent.stable Y p g := by
  let form : Y.tests.Test →ₗ[ℂ] ℂ :=
    ∑ q ∈ (Y.S.representatives p).reps, integrateForms (Y.S.measures q).ν
      (Y.E.restriction Y.S.χ Y.S.action q (Y.S.projection q)) (Y.s q)
  have eval (f : Y.tests.Test) : form f = Descent.stable Y p f := by
    unfold form
    rw [LinearMap.sum_apply]
    rfl
  rw [← eval, ← eval, map_smul, smul_eq_mul]

end Neighborhood

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary matching at the identity from exponential transport, the rows of the
neighborhood, the relative comparison and normalized Lie algebra transfer. -/
theorem exponentialTransfer : ExponentialTransferStatement.{u} := by
  classical
  intro orbital F _ _ _ _ _ X Y ψ A D P Q L M B C rel transfer f
  obtain ⟨c,hc⟩ := C.constant rel
  obtain ⟨t,_,_,src⟩ := orbital.1 X.G X.α X.D L C.trivial f
  obtain ⟨s,matchLie⟩ := transfer t
  obtain ⟨g,_,tgt⟩ := orbital.2 Y.H Y.J Y.θ Y.φ Y.E Y.S M B s
  refine ⟨c • g, ?_⟩
  refine Filter.mem_of_superset (Filter.preimage_mem_comap C.near) ?_
  intro δ hδ
  let p : C.Index := ⟨δ,hδ⟩
  let r := C.data p
  let d := (lieDiscriminantFactor F r.y.val : ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr r.nonzero
  have eq := (matchLie r.y.val r.ambient).2.2 r.R r.T
  have left : c * (∑ i, D.Δ r.y.val (r.R.point i) * P.J (r.R.point i) t) =
      d * Descent.sum A δ f := by
    unfold Descent.sum transferSum
    conv => rhs; rw [← Finset.sum_coe_sort, ← Equiv.sum_comp r.src]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := (src (r.src i).val ⟨_,r.src_mem i⟩ (r.src_exp i)).2 _ (r.src_measure i)
    change c * _ = d * (C.group p i * sourceOrbital X.D (r.src i).val f)
    erw [hc, Neighborhood.lie, e, LieKernel.Kernel.J, dite_eq_left (r.src_reg i)]
    change c * (_ * (_ * _)) = d * (c * (_ / d) * _)
    field_simp
    dsimp only [r]
    ac_rfl
  have right : (∑ j, Q.J (r.T.point j) s) = d * Descent.stable Y δ.val g := by
    unfold Descent.stable stableOrbitalIntegral
    conv => rhs; rw [← Finset.sum_coe_sort, ← Equiv.sum_comp r.tgt]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := (tgt _ (r.tgt_lift j) ⟨_,r.tgt_mem j⟩ (r.tgt_exp j)).2 (r.tgt j).val.property _
      (r.tgt_full j) (r.tgt_measure j)
    erw [LieKernel.Kernel.J, dite_eq_left (r.tgt_reg j), r.tgt_det, e]
  change Descent.stable Y δ.val (c • g) = Descent.sum A δ f
  apply mul_left_cancel₀ hd
  erw [Neighborhood.stable_smul (Y := Y) δ.val g c, mul_left_comm, ← right, ← eq, left]

end Langlands.Endoscopy.Transfer.Exponential
