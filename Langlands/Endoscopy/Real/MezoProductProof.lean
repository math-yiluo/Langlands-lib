import Langlands.Endoscopy.Real.MezoProductStatement

/-! # The local scalar for the real product comparison -/

set_option autoImplicit false

namespace Langlands.Endoscopy.Real

open Langlands.Analysis.OperatorIdeals SimultaneousTransfer
open scoped TensorProduct

universe u v p r i h s t

namespace Mezo

variable {A B : Factor.{u,v,p}} {d : Parameters A B} {D : ProductTests A B}
  {C : Coeff} {X : GLTests C A B} {a : Additive} {I : Type i}
  {H : Auxiliary.{u,v,p,s,t,h} d D} {F : Spectrum.{u,v,p,r,i} d X I}

/-- The regular rows determine the scalar comparison on all orbital classes. -/
theorem Transfers.mezo_eq_smul (R : Transfers X D a) : R.M = (R.ratio : ℂ) • R.T := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := X.X.kernel.mkQ_surjective x
  change R.M (X.X.classOf f) = (R.ratio : ℂ) • R.T (X.X.classOf f)
  apply R.determines.eq_of_eval_eq
  intro j
  rw [R.mezo_transfer f j, map_smul, R.artin_transfer f j]
  unfold Matching.row
  dsimp only
  rw [R.convert j, map_smul, LinearMap.smul_apply]

/-- Compare the vector integrals at `x` for the spectral operator and at
`scale • x` for the Whittaker operator on the same Hilbert space. -/
theorem Isolated.trace_eq_smul (E : Isolated F a) : F.trace E.k = (E.scale : ℂ) • E.N := by
  apply LinearMap.ext
  intro f
  let := X.space
  let := X.borelG
  obtain ⟨U, -, hU, hu⟩ := F.computes E.k f
  obtain ⟨W, hW, htr, hw⟩ := E.computes f
  have he : U = (E.scale : ℂ) • W := by
    apply ContinuousLinearMap.ext
    intro x
    rw [(hu x).2, E.comparison]
    simpa only [smul_apply, map_smul] using (hw ((E.scale : ℂ) • x)).2.symm
  change F.trace E.k f = (E.scale : ℂ) * E.N f
  rw [← hU, he, operatorTrace_smul _ W hW, htr]

/-- The normalized auxiliary form recovers the packet product on any
finite tensor sum in the transfer image. -/
private theorem stable_of_tensor (R : Transfers X D a) (J : H.PacketComparison)
    (E : Isolated F a) (f : X.X.Test) (z : A.tests.Q ⊗[ℂ] B.tests.Q)
    (hf : (R.T.comp X.X.classOf) f = D.includeTensor z) :
    (pair R J E).stable f = d.tensor z := by
  have hcomp : J.product.comp D.includeTensor = d.tensor := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, Auxiliary.PacketComparison.product, LinearMap.smul_apply,
      J.pure, Parameters.tensor_pure, smul_eq_mul, inv_mul_cancel_left₀ J.scale.ne_zero]
  change J.product ((R.T.comp X.X.classOf) f) = d.tensor z
  rw [hf, ← LinearMap.comp_apply, hcomp]

end Mezo

open Mezo

/-- Proportionality with a unique nonzero scalar on the available twisted tests. -/
theorem mezoProduct : MezoProductStatement.{u,v,p,r,i,h,s,t} := by
  intro A B d D C X a I _ H F R J E hs hd
  let P := pair R J E
  have hM := R.mezo_eq_smul
  have htr := E.trace_eq_smul
  have hsum (f : X.X.Test) : (∑ j, F.Δ j * F.trace j f) =
      (F.Δ E.k * (E.scale : ℂ)) * P.twisted f := by
    rw [Finset.sum_eq_single_of_mem E.k (Finset.mem_univ _) (fun j _ hj => by
      rw [E.off j hj, zero_mul]), htr, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    rfl
  have hbalance (f : X.X.Test) :
      (J.scale : ℂ) * (R.ratio : ℂ) * P.stable f =
      (F.Δ E.k * (E.scale : ℂ)) * P.twisted f := by
    obtain ⟨g, hg⟩ := D.Y.kernel.mkQ_surjective (R.M (X.X.classOf f))
    change D.Y.classOf g = R.M (X.X.classOf f) at hg
    calc
      _ = J.q (R.M (X.X.classOf f)) := by
        change _ * J.product (R.T (X.X.classOf f)) = _
        rw [hM, LinearMap.smul_apply, map_smul, Auxiliary.PacketComparison.product,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (J.scale : ℂ),
          mul_assoc, mul_inv_cancel_left₀ J.scale.ne_zero]
      _ = _ := by rw [← hg, J.descends, hs.2 f g hg, hsum]
  have hnum := mul_ne_zero J.scale.ne_zero R.ratio.ne_zero
  have hdet : F.Δ E.k ≠ 0 ∧ P.HasNonzeroTest := by
    rcases hd with ⟨hk, f, hf⟩ | ⟨z, ⟨f, hfe⟩, hz⟩
    · refine ⟨hk, f, fun hzero => ?_⟩
      have hn := mul_ne_zero (mul_ne_zero hk E.scale.ne_zero) hf
      exact hn ((hbalance f).symm.trans (by rw [hzero, mul_zero]))
    · have hf : P.stable f ≠ 0 := (stable_of_tensor R J E f z hfe).trans_ne hz
      refine ⟨fun hzero => ?_, f, hf⟩
      exact mul_ne_zero hnum hf ((hbalance f).trans (by rw [hzero, zero_mul, zero_mul]))
  have hden := mul_ne_zero hdet.1 E.scale.ne_zero
  let c := (J.scale : ℂ) * (R.ratio : ℂ) / (F.Δ E.k * (E.scale : ℂ))
  have hprop : P.twisted = c • P.stable := by
    apply LinearMap.ext
    intro f
    change P.twisted f = c * P.stable f
    apply mul_left_cancel₀ hden
    rw [← hbalance f, ← mul_assoc _ c]
    unfold c
    rw [mul_div_cancel₀ _ hden]
  refine ⟨hM, htr, hdet.1, hsum, c, div_ne_zero hnum hden, rfl, hprop, hdet.2, ?_⟩
  intro b hb
  obtain ⟨f, hf⟩ := hdet.2
  exact mul_right_cancel₀ hf (LinearMap.congr_fun (hb.symm.trans hprop) f)

end Langlands.Endoscopy.Real
