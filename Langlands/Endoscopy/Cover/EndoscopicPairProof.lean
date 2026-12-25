import Langlands.Endoscopy.Cover.EndoscopicPair
import Langlands.Topology.ComplexCharacterExtension

/-! # From signs to an adjoint cochain -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open Multiplicative Parameter

namespace EndoscopicPair

variable {I N Y W : Type*} [AddCommGroup N] [AddCommGroup Y] [Group W]
    {τ : Representation ℤ W N} {ρ : Representation ℤ W Y}

theorem basis_ext (e : Module.Basis I ℤ N) {a b : DualPoints N}
    (h : ∀ i, a (ofAdd (e i)) = b (ofAdd (e i))) : a = b := by
  have he : a.toAdditiveRight.toIntLinearMap = b.toAdditiveRight.toIntLinearMap := by
    apply e.ext
    intro i
    exact congrArg Additive.ofMul (h i)
  exact MonoidHom.ext fun n => congrArg Additive.toMul (DFunLike.congr_fun he n.toAdd)

theorem adjointPoint_basis (e : Module.Basis I ℤ N) (d : I → ℂˣ) (i : I) :
    adjointPoint e d (ofAdd (e i)) = d i := by
  change ((e.constr ℤ (fun a => Additive.ofMul (d a))) (e i)).toMul = _
  rw [Module.Basis.constr_basis]
  rfl

private lemma sign_square (e : Module.Basis I ℤ N) (d : I → ℂˣ) (hd : ∀ i, d i ^ 2 = 1) :
    adjointPoint e d ^ 2 = 1 := by
  apply basis_ext e
  intro i
  rw [MonoidHom.pow_apply, adjointPoint_basis, hd, MonoidHom.one_apply]

private lemma permute (e : Module.Basis I ℤ N) (π : W →* Equiv.Perm I)
    (hπ : ∀ σ i, τ σ (e i) = e (π σ i)) (d : I → ℂˣ) (σ : W) (i : I) :
    dualAct τ σ (adjointPoint e d) (ofAdd (e i)) = d ((π σ)⁻¹ i) := by
  change adjointPoint e d (ofAdd (τ σ⁻¹ (e i))) = _
  rw [hπ, map_inv, adjointPoint_basis]

private lemma adjoint_equivariant (f : τ.IntertwiningMap ρ) (σ : W) (a : DualPoints Y) :
    adjointMap f (dualAct ρ σ a) = dualAct τ σ (adjointMap f a) := by
  apply MonoidHom.ext
  intro v
  change a (ofAdd (ρ σ⁻¹ (f v.toAdd))) = a (ofAdd (f (τ σ⁻¹ v.toAdd)))
  rw [f.isIntertwining]

private lemma lift_normalized [TopologicalSpace W] (f : τ.IntertwiningMap ρ)
    (hf : Function.Injective f.toLinearMap) (c : W → DualPoints N)
    (hl : IsLocallyConstant c) (h1 : c 1 = 1) :
    ∃ x : W → DualPoints Y, IsLocallyConstant x ∧ x 1 = 1 ∧ ∀ σ, adjointMap f (x σ) = c σ := by
  have hfm : Function.Injective f.toLinearMap.toAddMonoidHom.toMultiplicative :=
    ofAdd.injective.comp (hf.comp toAdd.injective)
  choose g hg using fun d : DualPoints N => Topology.exists_complex_character_extension
    f.toLinearMap.toAddMonoidHom.toMultiplicative hfm d
  have h (d) : adjointMap f (g d) = d := hg d
  refine ⟨fun σ => g (c σ) * (g 1)⁻¹, hl.comp (fun d => g d * (g 1)⁻¹), ?_, ?_⟩
  · simp only [h1]
    exact mul_inv_cancel (g 1)
  · intro σ
    rw [map_mul, map_inv (adjointMap f), h, h]
    exact mul_inv_eq_iff_eq_mul.mpr (mul_one (c σ)).symm

private lemma locally_constant [TopologicalSpace W] {n : ℕ} (U : I → ℂ → ComplexGL n)
    (π : W →* Equiv.Perm I) (m : W → ComplexGL n) (ε : W → I → ℂˣ)
    (hπ : IsLocallyConstant π) (hm : IsLocallyConstant m)
    (hi : ∀ i, Function.Injective (U i)) (he : RootMultiplier U π m ε) :
    IsLocallyConstant ε := by
  apply (IsLocallyConstant.iff_eventually_eq ε).mpr
  intro σ
  filter_upwards [hπ.eventually_eq σ, hm.eventually_eq σ] with δ hp h
  funext i
  have eq := he δ i 1
  rw [hp, h, he] at eq
  apply Units.ext
  simpa only [mul_one] using (hi i eq).symm

end EndoscopicPair

open EndoscopicPair

theorem endoscopicPair : EndoscopicPairStatement := by
  intro W _ _ n I X Y N _ _ _ P b e ρ τ f π m U ε z c hf hπ hp hm h1 hi he hs hz
  have hl : IsLocallyConstant c := (locally_constant U π m ε hp hm hi he).comp (adjointPoint e)
  have hc : c 1 = 1 := by
    apply basis_ext e
    intro i
    change adjointPoint e (ε 1) (ofAdd (e i)) = 1
    rw [adjointPoint_basis]
    apply Units.ext
    have h := he 1 i 1
    simp only [h1, map_one, inv_one, Equiv.Perm.one_apply, one_mul, mul_one] at h
    exact (hi i h).symm
  have hd (σ δ) : c σ * dualAct τ σ (c δ) =
      c (σ * δ) * adjointMap f (TwoCocycle.eval ρ z (σ, δ)) := by
    apply basis_ext e
    intro i
    have h (a : DualPoints Y) :
        adjointMap f a (ofAdd (e i)) = simpleValues P b a i := by
      change a (ofAdd (f (e i))) = a (ofAdd (P.coroot i))
      rw [hf]
    dsimp only [c]
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, adjointPoint_basis, permute e π hπ,
      adjointPoint_basis, h, hz, mul_comm (ε (σ * δ) i), inv_mul_cancel_right]
  refine ⟨hl, hc, ?_, hd, ?_, ?_, ?_⟩
  · funext σ
    exact sign_square e _ (hs σ)
  · apply lift_normalized f _ c hl hc
    apply LinearMap.injective_of_linearIndependent e.span_eq
    have eq : f.toLinearMap ∘ e = fun i : b.support => P.coroot i := funext hf
    rw [eq]
    exact b.linearIndepOn_coroot.linearIndependent
  · intro x hx σ δ
    rw [MonoidHom.mem_ker, correctedFactor, map_mul, map_mul, map_inv (adjointMap f), map_mul,
      adjoint_equivariant, hx, hx, hx, hd, mul_comm (c (σ * δ)), mul_inv_cancel]
  · intro d hd'
    refine ⟨sign_square e d hd', fun σ => ?_⟩
    apply basis_ext e
    intro i
    dsimp only [c]
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, permute e π hπ,
      adjointPoint_basis, adjointPoint_basis, adjointPoint_basis]

end Langlands.Endoscopy.Cover
