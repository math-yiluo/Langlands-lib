import Langlands.Shimura.Unitary.Similitude
import Mathlib.Topology.Algebra.Group.Units

/-! # Topological transport of similitudes through ring equivalences -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {R S A B : Type*} [CommRing R] [CommRing S] [Ring A] [Ring B]
  [Algebra R A] [Algebra S B] [TopologicalSpace R] [TopologicalSpace S]
  [TopologicalSpace A] [TopologicalSpace B]
  (σ : AlgebraInvolution R A) (τ : AlgebraInvolution S B)
  (e : A ≃+* B) (s : R ≃+* S)
  (he : ∀ a, e (σ a) = τ (e a))
  (hs : ∀ r, e (algebraMap R A r) = algebraMap S B (s r))

/-- Similitudes, with their multipliers recorded, transport through two compatible
topological ring equivalences. -/
def similitudesHomeomorphOfRingEquivs
    (heF : Continuous e) (heB : Continuous e.symm)
    (hsF : Continuous s) (hsB : Continuous s.symm) : σ.similitudes ≃ₜ* τ.similitudes := by
  have he' (b : B) : e.symm (τ b) = σ (e.symm b) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hs' (r : S) : e.symm (algebraMap S B r) = algebraMap R A (s.symm r) := by
    apply e.injective
    rw [e.apply_symm_apply, hs, s.apply_symm_apply]
  let f := σ.map τ e.toRingHom s.toRingHom he hs
  let g := τ.map σ e.symm.toRingHom s.symm.toRingHom he' hs'
  refine ⟨{ toFun := f, invFun := g, map_mul' := f.map_mul, left_inv := ?_, right_inv := ?_ }, ?_, ?_⟩
  · intro x
    exact Subtype.ext (Prod.ext (Units.ext (e.symm_apply_apply _)) (Units.ext (s.symm_apply_apply _)))
  · intro x
    exact Subtype.ext (Prod.ext (Units.ext (e.apply_symm_apply _)) (Units.ext (s.apply_symm_apply _)))
  · change Continuous f
    apply Continuous.subtype_mk
    exact ((heF.units_map e.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((hsF.units_map s.toMonoidHom).comp (continuous_snd.comp continuous_subtype_val))
  · change Continuous g
    apply Continuous.subtype_mk
    exact ((heB.units_map e.symm.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((hsB.units_map s.symm.toMonoidHom).comp (continuous_snd.comp continuous_subtype_val))

@[simp] theorem similitudesHomeomorphOfRingEquivs_apply
    (heF : Continuous e) (heB : Continuous e.symm)
    (hsF : Continuous s) (hsB : Continuous s.symm) (x : σ.similitudes) :
    similitudesHomeomorphOfRingEquivs σ τ e s he hs heF heB hsF hsB x =
      σ.map τ e.toRingHom s.toRingHom he hs x := rfl

end Langlands.Shimura.AlgebraInvolution
