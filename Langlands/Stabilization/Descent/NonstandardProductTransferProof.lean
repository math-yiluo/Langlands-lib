import Langlands.Stabilization.Descent.NonstandardProductTransfer

/-! Tensor expansion of the sum of local transfers, with the component indices. -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard Filter
open scoped TensorProduct Local Classical _root_.Topology

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A H : Pinned F} {P Q : Pins V} {U : Ordinary.{u} A V} {W : Ordinary.{u} H V}
  {D : Comparison P Q} {G : Germs D} {B : G.BranchSum}

namespace Germs.BranchSum.Factors

variable (M : B.Factors)

theorem weight_prod (y : B.Index) : B.weight y = ∏ v, M.coefficient v (y v) := by
  simp only [weight, M.degree, Nat.cast_prod, coefficient, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

theorem total_eq : B.total = PiTensorProduct.map M.localTransfer := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro a
  simp only [LinearMap.compMultilinearMap_apply]
  rw [PiTensorProduct.map_tprod]
  simp only [total, localTransfer, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [M.weight_prod, branch, PiTensorProduct.map_tprod, MultilinearMap.map_smul_univ]

variable {M}

theorem Orbital.germs (ho : M.Orbital) (v : V) (a : (B.R v).aux.Q) :
    (D.data v).MatchesNear (G.p v) (G.q v) (M.first v a) (M.second v a) ∧
    ((D.data v).stableKernel (G.p v) (G.q v)).mkQ (M.first v a) = M.localTransfer v a := by
  obtain ⟨f, hf, hr⟩ := ho v a
  constructor
  · filter_upwards [hr] with c h r hc
    exact (h r hc).1.trans (h r hc).2.symm
  · let K := (D.data v).stableKernel (G.p v) (G.q v)
    have e : M.localTransfer v a = K.mkQ (∑ y, M.coefficient v y • f y) := by
      simp only [localTransfer, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        K, hf]
    rw [e]
    apply (Submodule.Quotient.eq K).mpr
    change ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row (D.triple v) (D.dg v) (D.dh v),
      r.AtValue (G.p v) (G.q v) c →
      r.left.form ((D.data v).first r) (M.first v a - ∑ y, M.coefficient v y • f y) = 0
    filter_upwards [hr] with c h r hc
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero]
    exact (h r hc).1

theorem Orbital.formula (ho : M.Orbital) {C : Chart U P} {E : Chart W Q} {L : Auxiliary U W}
    {t : (∀ v, (B.R v).aux.Q) → (L.system.input L.index).ordinary.Test}
    (ht : M.Products C E L t) : B.Formula C E L t := by
  intro a
  obtain ⟨φ, ψ, hφ, hψ, hf, hg⟩ := ht a
  refine Submodule.subset_span ⟨φ, ψ, hφ, hψ, Or.inl ⟨_, _, hf, hg, ?_, ?_⟩⟩
  · exact fun v => ⟨G.p v, G.q v, G.common v, (ho.germs v (a v)).1⟩
  · change B.total (PiTensorProduct.tprod ℂ a) = G.pure (fun v => M.first v (a v))
    rw [M.total_eq, PiTensorProduct.map_tprod, pure]
    exact congrArg (PiTensorProduct.tprod ℂ) (funext fun v => (ho.germs v (a v)).2.symm)

end Germs.BranchSum.Factors

theorem nonstandardProductTransfer : NonstandardProductTransferStatement.{u} := by
  intro F _ _ V P Q D G B M
  exact ⟨M.total_eq, fun ho _ _ _ _ _ _ _ _ ht => ho.formula ht⟩

end Langlands.Stabilization.Descent.Nonstandard
