import Langlands.Endoscopy.Weighted.DiagramFiniteForm

/-! # Realization of the geometric star action of a diagram -/

namespace Langlands.Endoscopy.Weighted
open LocalDuality

set_option maxHeartbeats 800000 in
/-- Pass to the finite Galois closure, realize the factored action and
return to the geometric torus with covariant cocharacter maps. -/
theorem diagramPinnedForm : DiagramPinnedFormStatement := by
  intro F _ _ D ρ h
  obtain ⟨L, hL, hρ⟩ := h
  let K := IntermediateField.normalClosure F L (SeparableClosure F)
  have hLK : L ≤ K := IntermediateField.le_normalClosure L
  have : FiniteDimensional F K := inferInstance
  have : IsGalois F K := IsGalois.normalClosure F L (SeparableClosure F)
  let r : Gal(SeparableClosure F/F) →* Gal(K/F) := AlgEquiv.restrictNormalHom K
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (SeparableClosure F)
  have hker : r.ker ≤ ρ.ker := by
    intro σ hσ
    apply MonoidHom.mem_ker.mpr
    apply hρ
    intro x hx
    let y : K := ⟨x, hLK hx⟩
    have hy : σ x = (r σ y).val := (AlgEquiv.restrictNormalHom_apply K σ y).symm
    rw [MonoidHom.mem_ker.mp hσ] at hy
    exact hy
  let ψ := r.liftOfSurjective hr ⟨ρ, hker⟩
  have hψ (σ : Gal(SeparableClosure F/F)) : ψ (σ.restrictNormal K) = ρ σ :=
    MonoidHom.liftOfRightInverse_comp_apply r _ (Function.rightInverse_surjInv hr) ⟨ρ, hker⟩ σ
  -- The geometric comparison initially goes from D to the realized datum.
  let A := DiagramFiniteForm.ofAction D ψ
  obtain ⟨d, e, hb, hs⟩ := A.lift
  refine ⟨{ group := A.model.group, pin := d }, e.symm, A.quasiSplit, ?_, ?_⟩
  · intro i
    have hi := hb (e.indexEquiv.symm i)
    rw [Equiv.apply_symm_apply] at hi
    exact hi.symm
  · intro σ y
    have hσ := hs σ
    rw [hψ] at hσ
    have he (z) : (ρ σ).val.coweightEquiv (e.coweightEquiv z) =
        e.coweightEquiv ((pinningStar d σ).val.coweightEquiv z) :=
      congrArg (fun f => f.coweightEquiv z) hσ
    -- The inverse comparison acts covariantly on cocharacters by e.coweightEquiv.
    have hc : e.symm.coweightEquiv.symm = e.coweightEquiv := by
      have h : e.symm.coweightEquiv = e.coweightEquiv.symm := LinearEquiv.ext fun _ => rfl
      rw [h, LinearEquiv.symm_symm]
    rw [hc]
    change e.coweightEquiv ((pinningStar d σ).val.coweightEquiv.symm y) =
      (ρ σ).val.coweightEquiv.symm (e.coweightEquiv y)
    rw [LinearEquiv.eq_symm_apply, he, LinearEquiv.apply_symm_apply]

end Langlands.Endoscopy.Weighted
