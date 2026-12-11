import Langlands.Representation.RealReductive.IndexDensity
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.Archimedean.EnvelopingInduction

/-!
# Differentials of finite-dimensional representations of `K`

Let `σ_K` be a representation of `K = R.maximalCompact` on `E` and `σ : 𝔨_ℂ → End E` its
differential in the sense of `RealReductiveGroup.IsKTypeDifferential`. This module proves:

* `IsKTypeDifferential.map_apply_conj`: `σ_K(k) σ(X) = σ(Ad(k) X) σ_K(k)` for `k ∈ K`,
  `X ∈ 𝔨_ℂ`;
* `IsKTypeDifferential.apply_mem`: every `K`-stable subspace is `σ(𝔨_ℂ)`-stable;
* `IsKTypeDifferential.restrict`: on a `K`-stable subspace `U` the restrictions of `σ_K` and `σ`
  again satisfy `IsKTypeDifferential`.

It also restricts representations and Lie algebra maps to stable subspaces
(`restrictRepresentation`, `restrictLieHom`) and transports intertwining relations from `L` to
the universal enveloping algebra `U(L)` (`lift_apply_mem`, `coe_lift_restrictLieHom_apply`,
`lift_intertwine`).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section Restrict

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {E : Type w} [AddCommGroup E] [Module ℂ E]

/-- The restriction of a representation `σ_K` of `K` to a `K`-stable subspace `U`. -/
def restrictRepresentation (σK : Representation ℂ K E) (U : Submodule ℂ E)
    (hU : ∀ k, ∀ e ∈ U, σK k e ∈ U) : Representation ℂ K U where
  toFun k := (σK k).restrict (hU k)
  map_one' := by ext; simp
  map_mul' k l := by ext; simp

@[simp]
theorem coe_restrictRepresentation_apply (σK : Representation ℂ K E) (U : Submodule ℂ E)
    (hU : ∀ k, ∀ e ∈ U, σK k e ∈ U) (k : K) (e : U) :
    ((restrictRepresentation σK U hU k e : U) : E) = σK k e :=
  rfl

/-- The restriction of a Lie algebra map `σ : L → End E` to a `σ(L)`-stable subspace `U`. -/
def restrictLieHom (σ : L →ₗ⁅ℂ⁆ Module.End ℂ E) (U : Submodule ℂ E)
    (hU : ∀ X, ∀ e ∈ U, σ X e ∈ U) : L →ₗ⁅ℂ⁆ Module.End ℂ U where
  toFun X := (σ X).restrict (hU X)
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp
  map_lie' {X Y} := by
    ext e
    simp [LieRing.of_associative_ring_bracket]

@[simp]
theorem coe_restrictLieHom_apply (σ : L →ₗ⁅ℂ⁆ Module.End ℂ E) (U : Submodule ℂ E)
    (hU : ∀ X, ∀ e ∈ U, σ X e ∈ U) (X : L) (e : U) :
    ((restrictLieHom σ U hU X e : U) : E) = σ X e :=
  rfl

/-- A subspace stable under `σ(L)` is stable under `σ(U(L))`. -/
theorem lift_apply_mem (σ : L →ₗ⁅ℂ⁆ Module.End ℂ E) (U : Submodule ℂ E)
    (hU : ∀ X, ∀ e ∈ U, σ X e ∈ U) (u : UniversalEnvelopingAlgebra ℂ L) {e : E} (he : e ∈ U) :
    UniversalEnvelopingAlgebra.lift ℂ σ u e ∈ U := by
  induction u using InfinitesimalCharacter.envInduction generalizing e with
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact U.smul_mem r he
  | ι X =>
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hU X e he
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply]
    exact ha (hb he)
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact U.add_mem (ha he) (hb he)

/-- The enveloping algebra acts on a stable subspace by restriction. -/
theorem coe_lift_restrictLieHom_apply (σ : L →ₗ⁅ℂ⁆ Module.End ℂ E) (U : Submodule ℂ E)
    (hU : ∀ X, ∀ e ∈ U, σ X e ∈ U) (u : UniversalEnvelopingAlgebra ℂ L) (e : U) :
    ((UniversalEnvelopingAlgebra.lift ℂ (restrictLieHom σ U hU) u e : U) : E) =
      UniversalEnvelopingAlgebra.lift ℂ σ u e := by
  induction u using InfinitesimalCharacter.envInduction generalizing e with
  | algebraMap r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, Submodule.coe_smul]
  | ι X =>
    simp only [UniversalEnvelopingAlgebra.lift_ι_apply, coe_restrictLieHom_apply]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ha, hb]

/-- An intertwining relation `A σ(X) = σ(α₀ X) A` on `L` extends to `U(L)`, for an algebra
endomorphism `α` of `U(L)` extending `α₀`. -/
theorem lift_intertwine (σ : L →ₗ⁅ℂ⁆ Module.End ℂ E) (A : Module.End ℂ E)
    (α : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L) (α₀ : L → L)
    (hα : ∀ X, α (UniversalEnvelopingAlgebra.ι ℂ X) = UniversalEnvelopingAlgebra.ι ℂ (α₀ X))
    (hA : ∀ X e, A (σ X e) = σ (α₀ X) (A e)) (u : UniversalEnvelopingAlgebra ℂ L) (e : E) :
    A (UniversalEnvelopingAlgebra.lift ℂ σ u e) =
      UniversalEnvelopingAlgebra.lift ℂ σ (α u) (A e) := by
  induction u using InfinitesimalCharacter.envInduction generalizing e with
  | algebraMap r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | ι X =>
    simp only [hα, UniversalEnvelopingAlgebra.lift_ι_apply, hA]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]

end Restrict

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G}

/-- A subspace of `𝔨_ℂ` that contains every tangent vector of a curve in `K` is everything:
the tangent vectors span `𝔨_ℂ` (`HarishChandraPair.IsCompatible.kAlgebra_le_span_tangent`). -/
theorem mem_of_forall_isPairTangent {S : Submodule ℂ R.harishChandraPair.kAlgebra}
    (h : ∀ (γ : ℝ → R.maximalCompact) (X : R.harishChandraPair.kAlgebra),
      R.IsPairTangent γ (X : R.complexLieAlgebra) → X ∈ S)
    (X : R.harishChandraPair.kAlgebra) : X ∈ S := by
  have hc := R.harishChandraPair_isCompatible
  have hX := hc.kAlgebra_le_span_tangent (X : R.complexLieAlgebra) X.2
  have hle : Submodule.span ℂ {Y : R.complexLieAlgebra |
      ∃ γ : ℝ → R.maximalCompact, R.harishChandraPair.IsTangent γ Y} ≤
      S.map (R.harishChandraPair.kAlgebra.incl : R.harishChandraPair.kAlgebra →ₗ⁅ℂ⁆
        R.complexLieAlgebra).toLinearMap := by
    rw [Submodule.span_le]
    rintro Y ⟨γ, hγ⟩
    have hYk := hc.tangent_mem_kAlgebra γ Y hγ
    exact ⟨⟨Y, hYk⟩, h γ ⟨Y, hYk⟩ hγ, rfl⟩
  obtain ⟨X', hX', hXX'⟩ := hle hX
  have hXeq : X' = X := Subtype.ext hXX'
  rwa [← hXeq]

variable {E : Type w} [AddCommGroup E] [Module ℂ E] {σK : Representation ℂ R.maximalCompact E}
  {σ : R.harishChandraPair.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E}

/-- **The differential is `Ad(K)`-equivariant**: `σ_K(k) σ(X) e = σ(Ad(k) X) σ_K(k) e`.
Along a curve `γ` with tangent vector `X`, the curve `k γ(t) k⁻¹` has tangent vector `Ad(k) X`,
and `ℓ(σ_K(k γ(t) k⁻¹) σ_K(k) e) = (ℓ ∘ σ_K(k))(σ_K(γ(t)) e)`; comparing the derivatives at `0`
gives the identity for tangent vectors, and these span `𝔨_ℂ`. -/
theorem IsKTypeDifferential.map_apply_conj (hσ : R.IsKTypeDifferential σK σ)
    (k : R.maximalCompact) (X : R.harishChandraPair.kAlgebra) (e : E) :
    σK k (σ X e) = σ (R.harishChandraPair.kAdLieHom k X) (σK k e) := by
  let S : Submodule ℂ R.harishChandraPair.kAlgebra :=
    { carrier := {X | ∀ e, σK k (σ X e) = σ (R.harishChandraPair.kAdLieHom k X) (σK k e)}
      add_mem' := fun {X Y} hX hY e => by
        simp only [map_add, LinearMap.add_apply, hX e, hY e]
      zero_mem' := fun e => by
        have h0 : σ 0 = 0 := σ.toLinearMap.map_zero
        have h0' : R.harishChandraPair.kAdLieHom k 0 = 0 :=
          (R.harishChandraPair.kAdLieHom k).toLinearMap.map_zero
        erw [h0', h0]
        rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      smul_mem' := fun c X hX e => by
        simp only [map_smul, LinearMap.smul_apply, hX e] }
  refine (mem_of_forall_isPairTangent (S := S) (fun γ X hX => ?_) X : X ∈ S) e
  intro e
  have hc := R.harishChandraPair_isCompatible
  have hconj : R.IsPairTangent (fun t => k * γ t * k⁻¹)
      ((R.harishChandraPair.kAdLieHom k X : R.harishChandraPair.kAlgebra) :
        R.complexLieAlgebra) :=
    hc.tangent_conj γ X hX k
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  have h1 := hσ.2 _ (R.harishChandraPair.kAdLieHom k X) hconj (σK k e) ℓ
  have h2 := hσ.2 γ X hX e (ℓ ∘ₗ σK k)
  have heq : (fun t => ℓ (σK (k * γ t * k⁻¹) (σK k e))) =
      fun t => (ℓ ∘ₗ σK k) (σK (γ t) e) := by
    have hk : σK k⁻¹ (σK k e) = e := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    funext t
    simp only [map_mul, Module.End.mul_apply, LinearMap.comp_apply, hk]
  rw [heq] at h1
  rw [map_sub, ← LinearMap.comp_apply ℓ (σK k), h2.unique h1, sub_self]

/-- **`K`-stable subspaces are `𝔨_ℂ`-stable.** If `U` is `σ_K(K)`-stable, `e ∈ U` and `ℓ`
vanishes on `U`, then `t ↦ ℓ(σ_K(γ(t)) e)` vanishes identically, so its derivative `ℓ(σ(X) e)`
at `0` is zero. -/
theorem IsKTypeDifferential.apply_mem (hσ : R.IsKTypeDifferential σK σ) {U : Submodule ℂ E}
    (hU : ∀ k, ∀ e ∈ U, σK k e ∈ U) (X : R.harishChandraPair.kAlgebra) {e : E} (he : e ∈ U) :
    σ X e ∈ U := by
  let S : Submodule ℂ R.harishChandraPair.kAlgebra :=
    { carrier := {X | ∀ e ∈ U, σ X e ∈ U}
      add_mem' := fun {X Y} hX hY e he => by
        simp only [map_add, LinearMap.add_apply]
        exact U.add_mem (hX e he) (hY e he)
      zero_mem' := fun e he => by
        have h0 : σ 0 = 0 := σ.toLinearMap.map_zero
        erw [h0]
        rw [LinearMap.zero_apply]
        exact U.zero_mem
      smul_mem' := fun c X hX e he => by
        simp only [map_smul, LinearMap.smul_apply]
        exact U.smul_mem c (hX e he) }
  refine (mem_of_forall_isPairTangent (S := S) (fun γ X hX => ?_) X : X ∈ S) e he
  intro e he
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have h := hσ.2 γ X hX e (φ ∘ₗ U.mkQ)
  have hzero : (fun t => (φ ∘ₗ U.mkQ) (σK (γ t) e)) = fun _ => (0 : ℂ) := by
    funext t
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero U).mpr (hU _ e he), map_zero]
  rw [hzero] at h
  have h0 := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  rwa [LinearMap.comp_apply, Submodule.mkQ_apply] at h0

/-- **Restriction to a `K`-stable subspace.** On a `σ_K(K)`-stable subspace `U`, the restricted
representation and the restricted differential (`U` is `σ(𝔨_ℂ)`-stable by `apply_mem`) again
satisfy `IsKTypeDifferential`: a linear functional on `U` extends to `E`. -/
theorem IsKTypeDifferential.restrict (hσ : R.IsKTypeDifferential σK σ) (U : Submodule ℂ E)
    (hU : ∀ k, ∀ e ∈ U, σK k e ∈ U) :
    R.IsKTypeDifferential (restrictRepresentation σK U hU)
      (restrictLieHom σ U fun X _ he => hσ.apply_mem hU X he) := by
  refine ⟨fun e ℓ => ?_, fun γ X hX e ℓ => ?_⟩
  · obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
    have h : (fun k => ℓ (restrictRepresentation σK U hU k e)) =
        fun k => ℓ' (σK k (e : E)) := by
      funext k
      rw [← hℓ', LinearMap.comp_apply, Submodule.subtype_apply,
        coe_restrictRepresentation_apply]
    rw [h]
    exact hσ.1 e ℓ'
  · obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
    have h : (fun t => ℓ (restrictRepresentation σK U hU (γ t) e)) =
        fun t => ℓ' (σK (γ t) (e : E)) := by
      funext t
      rw [← hℓ', LinearMap.comp_apply, Submodule.subtype_apply,
        coe_restrictRepresentation_apply]
    have hval : ℓ (restrictLieHom σ U (fun X _ he => hσ.apply_mem hU X he) X e) =
        ℓ' (σ X e) := by
      rw [← hℓ', LinearMap.comp_apply, Submodule.subtype_apply, coe_restrictLieHom_apply]
    rw [h, hval]
    exact hσ.2 γ X hX e ℓ'

end RealReductiveGroup

end Langlands.RealReductive
