import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Clifford.Twist

/-!
# Transfer of constituents through a representation of a larger group

Let `N` be a finite-index normal subgroup of `G`. Let `T` be a representation of `N` and
`ρ` an irreducible representation of `Γ` on the same space. The operators of `ρ` on a
finite-index subgroup `Γ₀` must occur among the operators of `T`. For each `w` in `Γ`,
the operator `ρ w` transports the action of `N` by conjugation by some element of `G`.
If two representations of `G` receive nonzero intertwiners from `T` on restriction to `N`
and the first representation is irreducible, there is a nonzero intertwiner from the
first restriction to the second.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uΓ uV uX uY

section Transfer

variable {G : Type uG} [Group G] (N : Subgroup G) [N.Normal]
variable {Γ : Type uΓ} [Group Γ] (Γ₀ : Subgroup Γ)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable {X : Type uX} [AddCommGroup X] [Module ℂ X] {Y : Type uY} [AddCommGroup Y] [Module ℂ Y]

/-- The translate `τ (g) ∘ f ∘ ρ (w⁻¹)` of an intertwiner `f` from `T` to the restriction of `τ`,
which is again such an intertwiner when conjugation by `g` on `N` matches conjugation by `ρ w`
on `T`. -/
def translateIntertwiner (ρ : Representation ℂ Γ V) (T : Representation ℂ N V)
    (τ : Representation ℂ G X) (f : IntertwiningMap T (τ.comp N.subtype)) (w : Γ) (g : G)
    (hg : ∀ h h' : N, (h' : G) = g * h * g⁻¹ → ρ w * T h = T h' * ρ w) :
    IntertwiningMap T (τ.comp N.subtype) where
  toLinearMap := τ g ∘ₗ f.toLinearMap ∘ₗ ρ w⁻¹
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    let h'' : N := ⟨g⁻¹ * h * g, by
      simpa using Subgroup.Normal.conj_mem' ‹N.Normal› (h : G) h.2 g⟩
    have hc := hg h'' h (by change (h : G) = g * (g⁻¹ * h * g) * g⁻¹; group)
    have h1 : ρ w⁻¹ (T h v) = T h'' (ρ w⁻¹ v) := by
      have h2 := congrArg (fun A : Module.End ℂ V => ρ w⁻¹ (A (ρ w⁻¹ v))) hc
      simp only [Module.End.mul_apply] at h2
      rw [← Module.End.mul_apply (ρ w⁻¹) (ρ w), ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply, ← Module.End.mul_apply (ρ w) (ρ w⁻¹), ← map_mul, mul_inv_cancel,
        map_one, Module.End.one_apply] at h2
      exact h2.symm
    change τ g (f (ρ w⁻¹ (T h v))) = τ h (τ g (f (ρ w⁻¹ v)))
    rw [h1]
    have h3 := Representation.IntertwiningMap.isIntertwining _ _ f h'' (ρ w⁻¹ v)
    change f (T h'' (ρ w⁻¹ v)) = τ (g⁻¹ * h * g) (f (ρ w⁻¹ v)) at h3
    rw [h3, ← Module.End.mul_apply (τ g), ← map_mul, ← Module.End.mul_apply (τ h), ← map_mul]
    congr 2
    group

theorem translateIntertwiner_apply (ρ : Representation ℂ Γ V) (T : Representation ℂ N V)
    (τ : Representation ℂ G X) (f : IntertwiningMap T (τ.comp N.subtype)) (w : Γ) (g : G)
    (hg : ∀ h h' : N, (h' : G) = g * h * g⁻¹ → ρ w * T h = T h' * ρ w) (v : V) :
    translateIntertwiner N ρ T τ f w g hg v = τ g (f (ρ w⁻¹ v)) :=
  rfl

/-- The vectors whose translates by `ρ` all lie in the kernel of `f` form a subrepresentation
of `ρ`. -/
def kernelTranslates (ρ : Representation ℂ Γ V) (T : Representation ℂ N V)
    (τ : Representation ℂ G X) (f : IntertwiningMap T (τ.comp N.subtype)) :
    Subrepresentation ρ where
  toSubmodule := ⨅ γ : Γ, (LinearMap.ker f.toLinearMap).comap (ρ γ)
  apply_mem_toSubmodule γ' v hv := by
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker] at hv ⊢
    intro γ
    rw [← Module.End.mul_apply, ← map_mul]
    exact hv (γ * γ')

omit [N.Normal] in
theorem kernelTranslates_eq_bot (ρ : Representation ℂ Γ V) (hρ : ρ.IsIrreducible)
    (T : Representation ℂ N V) (τ : Representation ℂ G X)
    (f : IntertwiningMap T (τ.comp N.subtype)) (hf : f ≠ 0) :
    kernelTranslates N ρ T τ f = ⊥ := by
  rcases hρ.eq_bot_or_eq_top (kernelTranslates N ρ T τ f) with h | h
  · exact h
  · exfalso
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v ∈ (kernelTranslates N ρ T τ f).toSubmodule := by
      rw [h]
      exact Submodule.mem_top
    simp only [kernelTranslates, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.mem_ker] at hv
    simpa using hv 1

variable [N.FiniteIndex] [Γ₀.FiniteIndex]

/-- **Transfer of constituents.** Let `N` be a normal subgroup of finite index of `G` and `Γ₀` a
subgroup of finite index of `Γ`. Let `T` be a representation of `N` and `ρ` an irreducible
representation of `Γ` on the same space, such that every element of `Γ₀` acts through `ρ` as some
element of `N` acts through `T`, and such that for every `w` in `Γ` some `g` in `G` has
conjugation on `N` matching conjugation by `ρ w` on the operators of `T`. If irreducible `τ` and
arbitrary `τ'` representations of `G` both receive nonzero intertwiners from `T` after
restriction to `N`, then there is a nonzero intertwiner between the restrictions of `τ` and `τ'`
to `N`. -/
theorem exists_intertwining_comp_subtype (ρ : Representation ℂ Γ V) (hρ : ρ.IsIrreducible)
    (T : Representation ℂ N V) (hΓ₀ : ∀ x : Γ₀, ∃ h : N, ρ x = T h) (g : Γ → G)
    (hg : ∀ (w : Γ) (h h' : N), (h' : G) = g w * h * (g w)⁻¹ → ρ w * T h = T h' * ρ w)
    (τ : Representation ℂ G X) (hτ : τ.IsIrreducible) (τ' : Representation ℂ G Y)
    (f : IntertwiningMap T (τ.comp N.subtype)) (hf : f ≠ 0)
    (f' : IntertwiningMap T (τ'.comp N.subtype)) (hf' : f' ≠ 0) :
    ∃ P : IntertwiningMap (τ.comp N.subtype) (τ'.comp N.subtype), P ≠ 0 := by
  classical
  let Q := Γ ⧸ Γ₀
  let : Fintype Q := Fintype.ofFinite (Γ ⧸ Γ₀)
  let fq : Q → IntertwiningMap T (τ.comp N.subtype) := fun q =>
    translateIntertwiner N ρ T τ f q.out (g q.out) (hg q.out)
  have : IsSemisimpleModule (MonoidAlgebra ℂ N) (Representation.asModule (τ.comp N.subtype)) :=
    FiniteIndexRestriction.isSemisimpleModule_asModule τ N hτ
  let Φ : Representation.asModule T →ₗ[MonoidAlgebra ℂ N] (Q → Representation.asModule (τ.comp N.subtype)) :=
    LinearMap.pi fun q => Representation.IntertwiningMap.equivLinearMapAsModule _ _ (fq q)
  have hinj : ∀ v : V, (∀ q : Q, τ (g q.out) (f (ρ q.out⁻¹ v)) = 0) → v = 0 := by
    intro v hv'
    have hK : v ∈ (kernelTranslates N ρ T τ f).toSubmodule := by
      change v ∈ ⨅ γ : Γ, (LinearMap.ker f.toLinearMap).comap (ρ γ)
      rw [Submodule.mem_iInf]
      intro γ
      rw [Submodule.mem_comap, LinearMap.mem_ker]
      obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul Γ₀ γ⁻¹
      have hγ : γ = (x : Γ) * (QuotientGroup.mk γ⁻¹ : Q).out⁻¹ := by
        rw [hx]
        group
      obtain ⟨h, hh⟩ := hΓ₀ x
      have h0 : f (ρ (QuotientGroup.mk γ⁻¹ : Q).out⁻¹ v) = 0 := by
        have h1 := hv' (QuotientGroup.mk γ⁻¹)
        have h2 := congrArg (τ (g (QuotientGroup.mk γ⁻¹ : Q).out)⁻¹) h1
        rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply] at h2
      change f (ρ γ v) = 0
      rw [hγ, map_mul, Module.End.mul_apply, hh]
      have h3 := Representation.IntertwiningMap.isIntertwining _ _ f h
        (ρ (QuotientGroup.mk γ⁻¹ : Q).out⁻¹ v)
      rw [h3, h0, map_zero]
    rw [kernelTranslates_eq_bot N ρ hρ T τ f hf] at hK
    exact hK
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact hinj v fun q => congrFun (LinearMap.mem_ker.mp hv) q
  let g' := Representation.IntertwiningMap.equivLinearMapAsModule _ _ f'
  obtain ⟨k, hk⟩ := IsSemisimpleModule.extension_property Φ hΦ g'
  have hg' : ∃ v : Representation.asModule T, g' v ≠ 0 := by
    by_contra! h
    apply hf'
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact h v
  obtain ⟨v, hv⟩ := hg'
  have hsum : Φ v = ∑ q : Q, Pi.single q (Φ v q) := (Finset.univ_sum_single (Φ v)).symm
  have hq : ∃ q : Q, k (Pi.single q (Φ v q)) ≠ 0 := by
    by_contra! h
    apply hv
    rw [← hk, LinearMap.comp_apply, hsum, map_sum]
    exact Finset.sum_eq_zero fun q _ => h q
  obtain ⟨q, hq⟩ := hq
  let k' := k ∘ₗ LinearMap.single (MonoidAlgebra ℂ N) _ q
  refine ⟨(Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm k', fun h => hq ?_⟩
  have h1 := congrArg (fun P : IntertwiningMap (τ.comp N.subtype) (τ'.comp N.subtype) =>
    Representation.IntertwiningMap.equivLinearMapAsModule _ _ P) h
  simp only [LinearEquiv.apply_symm_apply, map_zero] at h1
  have h2 := congrArg (fun L : Representation.asModule (τ.comp N.subtype) →ₗ[MonoidAlgebra ℂ N]
    Representation.asModule (τ'.comp N.subtype) => L (Φ v q)) h1
  exact h2

end Transfer

end Langlands.Clifford
