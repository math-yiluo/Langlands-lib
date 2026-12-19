import Langlands.Endoscopy.Parameter.SpecialDeligne
import Langlands.Endoscopy.Parameter.LocalWeilDeligne
import Langlands.Weil.Local.BlockSumParameter
import Langlands.WeilDeligne.ParameterNormalFormProof

/-! # Extending the action on blocks and their sums -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.DeligneExtension
open WeilDeligneRepresentation Weil.Local
open scoped TensorProduct DirectSum
universe u v

variable {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (ν : WeilNorm W) {χ : W →* ℂˣ}

/-- A lift of a pair, in its original vector space. The graph condition uses the
geometric norm. The coefficient condition includes the differential on the upper root. -/
def Realizes (B : WeilDeligneRepresentation.{0,u,v} ℂ W χ) : Prop :=
  ∃ ρ : Representation ℂ (W × SL₂) B,
    (∀ w, Module.End.IsSemisimple (ρ (w,1))) ∧
    (∀ w, ρ (w, ν.diagonal w) = B.representation w) ∧
    ∀ (x : B) (l : B →ₗ[ℂ] ℂ), Coeff (fun s => l (ρ (1,s) x)) (l (B.monodromy x))

private theorem coeff_zero : Coeff (fun _ => 0) 0 :=
  ⟨regular_const _, hasDerivAt_const _ _⟩

theorem realizes_block (h : ∀ w, (χ w : ℂ) = (ν.norm w : ℂ))
    (A : FiniteRepresentation.{0,u,v} ℂ W) (hA : ∀ w, Module.End.IsSemisimple (A.representation w))
    (n : ℕ+) : Realizes ν (block χ A n) := by
  let α : Representation ℂ (W × SL₂) A := A.representation.comp (MonoidHom.fst W SL₂)
  refine ⟨Representation.tprod α (specialLift n ν), fun w => ?_, fun w => ?_, ?_⟩
  · apply BlockSumParameter.isSemisimple_tensorMap (hA w)
    change Module.End.IsSemisimple ((ν.half w : ℂ) ^ (n.val-1) • specialAction n 1)
    rw [map_one]
    exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id
  · change TensorProduct.map (A.representation w) (specialLift n ν (w, ν.diagonal w)) = _
    rw [specialLift_graph n ν χ h]
    rfl
  · intro x l
    change A ⊗[ℂ] (Fin n → ℂ) at x
    change (A ⊗[ℂ] (Fin n → ℂ)) →ₗ[ℂ] ℂ at l
    change Coeff (fun s => l (Representation.tprod α (specialLift n ν) (1,s) x))
      (l ((TensorProduct.map (0 : Module.End ℂ A) (LinearMap.id : Module.End ℂ (Fin n → ℂ)) +
        TensorProduct.map (LinearMap.id : Module.End ℂ A) (Special.raising ℂ n)) x))
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add]; exact hx.add hy
    | tmul x y =>
      have he (s : SL₂) : Representation.tprod α (specialLift n ν) (1,s) (x ⊗ₜ[ℂ] y) =
          x ⊗ₜ[ℂ] specialAction n s y := by
        rw [Representation.tprod_apply, TensorProduct.map_tmul]
        change A.representation 1 x ⊗ₜ[ℂ] ((ν.half 1 : ℂ) ^ (n.val-1) • specialAction n s y) = _
        simp
      simp only [he, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul,
        zero_add, LinearMap.id_apply]
      exact specialAction_coeff n y (l.comp (TensorProduct.mk ℂ A (Fin n → ℂ) x))

theorem realizes_sum {k : ℕ} (B : Fin k → WeilDeligneRepresentation.{0,u,v} ℂ W χ)
    (h : ∀ i, Realizes ν (B i)) : Realizes ν (directSum B) := by
  choose ρ hρ hg hc using h
  refine ⟨Representation.directSum ρ, fun w => BlockSumParameter.isSemisimple_lmap
    (fun i => hρ i w), fun w => ?_, ?_⟩
  · change DirectSum.lmap (fun i => ρ i (w,ν.diagonal w)) = _
    simp only [hg]
    rfl
  · intro x l
    change (⨁ i, B i) at x
    change (⨁ i, B i) →ₗ[ℂ] ℂ at l
    change Coeff (fun s => l (DirectSum.lmap (fun i => ρ i (1,s)) x))
      (l (DirectSum.lmap (fun i => (B i).monodromy) x))
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]; exact coeff_zero
    | add x y hx hy => simp only [map_add]; exact hx.add hy
    | of i x =>
      let e := DirectSum.lof ℂ (Fin k) (fun j => (B j : Type v)) i
      change Coeff (fun s => l (DirectSum.lmap (fun j => ρ j (1,s)) (e x)))
        (l (DirectSum.lmap (fun j => (B j).monodromy) (e x)))
      simp only [e, DirectSum.lmap_lof]
      exact hc i x (l.comp e)

theorem realizes_of_equiv {A B : WeilDeligneRepresentation.{0,u,v} ℂ W χ}
    (e : WeilDeligneRepresentation.Equiv A B) (h : Realizes ν B) : Realizes ν A := by
  obtain ⟨ρ, hs, hg, hc⟩ := h
  let f := e.representationEquiv.toLinearEquiv
  let τ : Representation ℂ (W × SL₂) A :=
    (LinearEquiv.conjAlgEquiv ℂ f.symm).toMonoidHom.comp ρ
  have he (t : W × SL₂) (x : A) : τ t x = f.symm (ρ t (f x)) := rfl
  refine ⟨τ, fun w => ?_, fun w => ?_, fun x l => ?_⟩
  · refine (LinearEquiv.isSemisimple_iff (τ (w,1)) (ρ (w,1)) f ?_).mpr (hs w)
    apply LinearMap.ext
    intro x
    exact f.apply_symm_apply _
  · apply LinearMap.ext
    intro x
    rw [he, hg, LinearEquiv.symm_apply_eq]
    exact (LinearMap.congr_fun (e.representationEquiv.toIntertwiningMap.2 w) x).symm
  · have hn : f (A.monodromy x) = B.monodromy (f x) := LinearMap.congr_fun e.comm_monodromy x
    have h := hc (f x) (l.comp f.symm.toLinearMap)
    rw [← hn, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    exact h

/-- Every Frobenius-semisimple local pair admits an algebraic Deligne action
with semisimple commuting Weil action, irrespective of the carrier universe. -/
theorem realizes_parameter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (A : LocalWeilDeligneRepresentation.{u,v} F) (h : IsLocalFrobeniusSemisimpleParameter F A) :
    Realizes (localGeometricNorm F) A := by
  obtain ⟨hn, hk⟩ := localFrobeniusHypothesesFor F
  obtain ⟨k, d, hd, ⟨e⟩⟩ := (Blocks.parameterNormalForm.{u,v} _ _ _ _
    (localDegree_surjective F) hn hk).1 A h
  apply realizes_of_equiv _ e
  apply realizes_sum
  intro i
  exact realizes_block _ (localGeometricNorm_spec F) (d i).representation
    (isSemisimple_of_isContinuous_isIrreducible F
      ((localWeilContinuity F (d i).representation).2.2.1.mpr (hd i).2) (hd i).1)
    ⟨(d i).length, (d i).length_pos⟩

end Langlands.Endoscopy.Parameter.DeligneExtension
