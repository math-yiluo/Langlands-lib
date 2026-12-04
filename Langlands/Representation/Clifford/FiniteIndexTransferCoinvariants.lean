import Langlands.Representation.Clifford.FiniteIndexTransfer
import Langlands.Representation.Aubert.FiniteProductCoinvariants

/-! # Descent of coinvariant nonvanishing by finite-index transfer -/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uΓ uV uW

variable {G : Type uG} [Group G] (N : Subgroup G) [N.Normal] [N.FiniteIndex]
  {Γ : Type uΓ} [Group Γ] (Γ₀ : Subgroup Γ) [Γ₀.FiniteIndex]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ Γ V) (T : Representation ℂ N V) (τ : Representation ℂ G W)
  (f : IntertwiningMap T (τ.comp N.subtype)) (g : Γ → G)
  (hg : ∀ (w : Γ) (h h' : N), (h' : G) = g w * h * (g w)⁻¹ → ρ w * T h = T h' * ρ w)

local notation "Q" => Γ ⧸ Γ₀
local notation "ρp" => (Aubert.FiniteProduct.representation (fun _ : Q => τ.comp N.subtype))

/-- The finite family of translated intertwiners, indexed by representatives of the
quotient of the group of the full tensor. -/
def translateIntertwinerToProduct : IntertwiningMap T ρp where
  toLinearMap := LinearMap.pi fun q => (translateIntertwiner N ρ T τ f q.out (g q.out) (hg q.out)).toLinearMap
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    funext q
    exact (translateIntertwiner N ρ T τ f q.out (g q.out) (hg q.out)).isIntertwining _ _ h v

local notation "F" => translateIntertwinerToProduct N Γ₀ ρ T τ f g hg

omit [N.FiniteIndex] [Γ₀.FiniteIndex] in
/-- The combined translate map is injective when the full source action is irreducible. -/
theorem translateIntertwinerToProduct_injective
    (hρ : ρ.IsIrreducible) (hΓ₀ : ∀ x : Γ₀, ∃ h : N, ρ x = T h) (hf : f ≠ 0) :
    Function.Injective (F) := by
  apply (injective_iff_map_eq_zero (F)).mpr
  intro v hv
  have hK : v ∈ (kernelTranslates N ρ T τ f).toSubmodule := by
    change v ∈ ⨅ γ : Γ, (LinearMap.ker f.toLinearMap).comap (ρ γ)
    rw [Submodule.mem_iInf]
    intro γ
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul Γ₀ γ⁻¹
    let q : Q := QuotientGroup.mk γ⁻¹
    have hγ : γ = (x : Γ) * q.out⁻¹ := by
      change γ = (x : Γ) * (QuotientGroup.mk γ⁻¹ : Q).out⁻¹
      rw [hx]
      group
    have hq : τ (g q.out) (f (ρ q.out⁻¹ v)) = 0 := congrFun hv q
    have hh := congrArg (τ (g q.out)⁻¹) hq
    have hzero : f (ρ q.out⁻¹ v) = 0 := by
      rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hh
    obtain ⟨b, hb⟩ := hΓ₀ x
    rw [hγ, map_mul, Module.End.mul_apply, hb]
    change f (T b (ρ q.out⁻¹ v)) = 0
    rw [f.isIntertwining, hzero, map_zero]
  rw [kernelTranslates_eq_bot N ρ hρ T τ f hf] at hK
  exact hK

include g hg in
/-- Coinvariants of the source of a nonzero restriction intertwiner vanish whenever the
coinvariants of the restricted irreducible target vanish. -/
theorem subsingleton_coinvariants_of_transfer
    (hρ : ρ.IsIrreducible) (hΓ₀ : ∀ x : Γ₀, ∃ h : N, ρ x = T h)
    (hτ : τ.IsIrreducible) (hf : f ≠ 0) (U : Subgroup N)
    (hU : Subsingleton (Jacquet.Coinvariants (τ.comp N.subtype) U)) :
    Subsingleton (Jacquet.Coinvariants T U) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : IsSemisimpleModule (MonoidAlgebra ℂ N) (asModule (τ.comp N.subtype)) :=
    FiniteIndexRestriction.isSemisimpleModule_asModule τ N hτ
  let τN : Representation ℂ N W := τ.comp N.subtype
  let j : asModule T →ₗ[MonoidAlgebra ℂ N] (Q → asModule τN) :=
    LinearMap.pi fun q => IntertwiningMap.equivLinearMapAsModule _ _
      (translateIntertwiner N ρ T τ f q.out (g q.out) (hg q.out))
  have hj : Function.Injective j := by
    intro x y he
    apply T.asModuleEquiv.injective
    apply translateIntertwinerToProduct_injective N Γ₀ ρ T τ f g hg hρ hΓ₀ hf
    funext q
    exact congrArg τN.asModuleEquiv (congrFun he q)
  obtain ⟨l, hl⟩ := IsSemisimpleModule.extension_property j hj
    (LinearMap.id : asModule T →ₗ[MonoidAlgebra ℂ N] asModule T)
  let r : (Q → W) →ₗ[ℂ] (Q → asModule τN) :=
    LinearMap.pi fun q => τN.asModuleEquiv.symm.toLinearMap.comp (LinearMap.proj q)
  let p : IntertwiningMap ρp T :=
    { toLinearMap := T.asModuleEquiv.toLinearMap.comp ((l.restrictScalars ℂ).comp r)
      isIntertwining' := fun a => by
        apply LinearMap.ext
        intro x
        apply T.asModuleEquiv.symm.injective
        change T.asModuleEquiv.symm (T.asModuleEquiv (l (r (ρp a x)))) =
          T.asModuleEquiv.symm (T a (T.asModuleEquiv (l (r x))))
        rw [LinearEquiv.symm_apply_apply, asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply,
          ← map_smul]
        congr 1
        funext q
        exact asModuleEquiv_symm_map_rho τN a (x q) }
  have hp (x : V) : p (F x) = x := by
    have he := DFunLike.congr_fun hl (T.asModuleEquiv.symm x)
    exact congrArg T.asModuleEquiv he
  let : Subsingleton (Jacquet.Coinvariants (τ.comp N.subtype) U) := hU
  let : Subsingleton (Jacquet.Coinvariants ρp U) :=
    (Aubert.FiniteProduct.coinvariantsEquiv (fun _ : Q => τ.comp N.subtype) U).injective.subsingleton
  let a := Jacquet.map U ⊥ bot_le p
  have hx (x : V) : Jacquet.mk T U x = 0 := by
    rw [← hp x, ← Jacquet.map_mk U ⊥ bot_le p]
    change a (Jacquet.mk ρp U (F x)) = 0
    rw [Subsingleton.elim (Jacquet.mk ρp U (F x)) 0, map_zero]
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Jacquet.mk_surjective T U x
  obtain ⟨y, rfl⟩ := Jacquet.mk_surjective T U y
  exact (hx x).trans (hx y).symm

end Langlands.Clifford
