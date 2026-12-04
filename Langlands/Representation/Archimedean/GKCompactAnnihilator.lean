import Langlands.Automorphic.CuspidalAdmissible.CompactCasimirAnnihilator
import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.Representation.Archimedean.GKModule

/-!
# Uniform polynomial annihilators on the images of compact intertwiners

Let `ρ k` (`k ∈ K`) be a family of operators on a complex vector space `V`, and let `T` be an
operator on `V` that preserves every subspace of `ι → V` (for finite `ι`) stable under the
componentwise action of every `ρ k`. For a family `σ k` of maps of `ℂ^m`, one monic
polynomial in `T` kills the image of every linear map `φ : ℂ^m → V` with
`φ (σ k v) = ρ k (φ v)` (`exists_monic_annihilator_of_piStable`).

For a `(𝔤, K)`-module whose compact derivatives are given by `π` on the tangent vectors of
compatible pair data, every `π X` with `X ∈ 𝔨` preserves such componentwise stable subspaces
(`isPiStable_of_mem_kAlgebra`).
-/

noncomputable section

universe uK uL u

open Polynomial Matrix Langlands.Automorphic.CuspidalAdmissible

set_option autoImplicit false

namespace Langlands.Automorphic.CuspidalAdmissible.IsPiStable

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {ι : Type*} {W : Submodule ℂ (ι → V)}

/-- The identity preserves every subspace. -/
theorem one : IsPiStable (1 : Module.End ℂ V) W := fun _ hw => hw

/-- Componentwise stability is preserved by scalar multiples. -/
theorem smul {T : Module.End ℂ V} (hT : IsPiStable T W) (c : ℂ) : IsPiStable (c • T) W :=
  fun w hw => W.smul_mem c (hT w hw)

/-- Componentwise stability is preserved by differences. -/
theorem sub {S T : Module.End ℂ V} (hS : IsPiStable S W) (hT : IsPiStable T W) :
    IsPiStable (S - T) W :=
  fun w hw => W.sub_mem (hS w hw) (hT w hw)

end Langlands.Automorphic.CuspidalAdmissible.IsPiStable

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- **Uniform annihilator.** If `T` preserves every subspace of `ι → V` stable under the
componentwise action of all `ρ k`, then one monic polynomial in `T` kills the image of every
map `φ : ℂ^m → V` intertwining `σ` with `ρ`. -/
theorem exists_monic_annihilator_of_piStable {K : Type uK} (ρ : K → Module.End ℂ V)
    (T : Module.End ℂ V)
    (hT : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → V)),
      (∀ k, IsPiStable (ρ k) W) → IsPiStable T W)
    {m : ℕ} (σ : K → (Fin m → ℂ) → (Fin m → ℂ)) :
    ∃ p : ℂ[X], p.Monic ∧ ∀ φ : (Fin m → ℂ) →ₗ[ℂ] V,
      (∀ k v, φ (σ k v) = ρ k (φ v)) → ∀ v, aeval T p (φ v) = 0 := by
  classical
  let Φ : Set ((Fin m → ℂ) →ₗ[ℂ] V) := {φ | ∀ k v, φ (σ k v) = ρ k (φ v)}
  let 𝒮 : Set (Submodule ℂ (Fin m → ℂ)) :=
    {N | ∃ s : Finset ((Fin m → ℂ) →ₗ[ℂ] V), (↑s ⊆ Φ) ∧ N = ⨅ φ ∈ s, LinearMap.ker φ}
  obtain ⟨N₀, ⟨s₀, hs₀, hN₀⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule ℂ (Fin m → ℂ))).has_min 𝒮
      ⟨⊤, ∅, by simp, by simp⟩
  -- the minimal common kernel lies in the kernel of every intertwining map
  have hker : ∀ φ ∈ Φ, ∀ v ∈ N₀, φ v = 0 := by
    intro φ hφ v hv
    have hmem : LinearMap.ker φ ⊓ N₀ ∈ 𝒮 := by
      refine ⟨insert φ s₀, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset hφ hs₀
      · rw [Finset.iInf_insert, hN₀]
    have hle : LinearMap.ker φ ⊓ N₀ ≤ N₀ := inf_le_right
    have heq : LinearMap.ker φ ⊓ N₀ = N₀ := by
      by_contra hne
      exact hmin _ hmem (lt_of_le_of_ne hle hne)
    have : v ∈ LinearMap.ker φ ⊓ N₀ := by rw [heq]; exact hv
    exact this.1
  -- the fixed finite family and its range
  let ι₀ : Type u := {x // x ∈ s₀}
  let Φ₀ : (Fin m → ℂ) →ₗ[ℂ] (ι₀ → V) := LinearMap.pi fun ψ => ψ.1
  let R₀ := LinearMap.range Φ₀
  have hR₀ : ∀ k, IsPiStable (ρ k) R₀ := by
    rintro k _ ⟨v, rfl⟩
    refine ⟨σ k v, funext fun ψ => ?_⟩
    exact hs₀ ψ.2 k v
  have hT₀ : ∀ w ∈ R₀, piEnd ι₀ T w ∈ R₀ := hT ι₀ R₀ hR₀
  refine ⟨((piEnd ι₀ T).restrict hT₀).charpoly, LinearMap.charpoly_monic _, ?_⟩
  intro φ hφ v
  set p := ((piEnd ι₀ T).restrict hT₀).charpoly
  -- the enlarged family
  let ι₁ : Type u := Option ι₀
  let Φ₁ : (Fin m → ℂ) →ₗ[ℂ] (ι₁ → V) :=
    LinearMap.pi fun o => Option.elim o φ fun ψ => ψ.1
  let R₁ := LinearMap.range Φ₁
  have hR₁ : ∀ k, IsPiStable (ρ k) R₁ := by
    rintro k _ ⟨v, rfl⟩
    refine ⟨σ k v, funext fun o => ?_⟩
    cases o with
    | none => exact hφ k v
    | some ψ => exact hs₀ ψ.2 k v
  have hT₁ : ∀ w ∈ R₁, piEnd ι₁ T w ∈ R₁ := hT ι₁ R₁ hR₁
  obtain ⟨v', hv'⟩ : aeval (piEnd ι₁ T) p (Φ₁ v) ∈ R₁ :=
    aeval_mem_of_stable _ hT₁ p ⟨v, rfl⟩
  -- forgetting the new coordinate
  let P : (ι₁ → V) →ₗ[ℂ] (ι₀ → V) := LinearMap.pi fun ψ => LinearMap.proj (some ψ)
  have hP : ∀ w, P (piEnd ι₁ T w) = piEnd ι₀ T (P w) := fun w => rfl
  have hPΦ : ∀ x, P (Φ₁ x) = Φ₀ x := fun x => rfl
  have h0 : Φ₀ v' = 0 := by
    rw [← hPΦ, hv', aeval_intertwine P hP, hPΦ]
    exact aeval_charpoly_restrict_apply _ hT₀ ⟨v, rfl⟩
  have hv'N : v' ∈ N₀ := by
    rw [hN₀]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro ψ hψ
    exact congrFun h0 ⟨ψ, hψ⟩
  have hnone : (LinearMap.proj none : (ι₁ → V) →ₗ[ℂ] V)
      (aeval (piEnd ι₁ T) p (Φ₁ v)) = aeval T p (φ v) :=
    aeval_intertwine (A := piEnd ι₁ T) (A' := T) (LinearMap.proj none) (fun w => rfl) p
      (Φ₁ v)
  rw [← hnone, ← hv']
  exact hker φ hφ v' hv'N

/-- **Finite intertwiner spaces from a uniform annihilator.** Let `V` be a subspace of `S`,
`ρ` a representation of `K` on `V`, and `T` an operator on `V` that is the restriction of an
operator `D` on `S` and preserves every subspace of `ι → V` stable under the componentwise
action of all `ρ k`. If the kernel of `p(D)` is finite-dimensional for every monic polynomial
`p`, then the `K`-intertwiners from every matrix representation of `K` to `ρ` form a
finite-dimensional space. -/
theorem finiteDimensional_gkIntertwiners_of_piStable {K : Type uK} [Group K] {S : Type u}
    [AddCommGroup S] [Module ℂ S] {V : Submodule ℂ S} (ρ : Representation ℂ K V)
    (T : Module.End ℂ V) (D : Module.End ℂ S) (hTD : ∀ v : V, V.subtype (T v) = D (V.subtype v))
    (hT : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → V)),
      (∀ k, IsPiStable (ρ k) W) → IsPiStable T W)
    (hD : ∀ p : ℂ[X], p.Monic → FiniteDimensional ℂ (LinearMap.ker (aeval D p)))
    (m : ℕ) (τ : K →* Matrix (Fin m) (Fin m) ℂ) :
    FiniteDimensional ℂ (gkIntertwiners ρ m τ) := by
  obtain ⟨p, hp, hpann⟩ :=
    exists_monic_annihilator_of_piStable (fun k => ρ k) T hT (fun k x => τ k *ᵥ x)
  have hmem : ∀ φ ∈ gkIntertwiners ρ m τ, ∀ x,
      V.subtype (φ x) ∈ LinearMap.ker (aeval D p) := by
    intro φ hφ x
    have h1 := aeval_intertwine (A := T) (A' := D) V.subtype hTD p (φ x)
    rw [hpann φ (fun k v => hφ k v) x, map_zero] at h1
    exact h1.symm
  have := hD p hp
  let Φ : gkIntertwiners ρ m τ →ₗ[ℂ] ((Fin m → ℂ) →ₗ[ℂ] LinearMap.ker (aeval D p)) :=
    { toFun := fun φ => LinearMap.codRestrict _ (V.subtype ∘ₗ (φ : (Fin m → ℂ) →ₗ[ℂ] V))
        (hmem φ φ.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective Φ fun φ₁ φ₂ h => ?_
  refine Subtype.ext (LinearMap.ext fun x => Subtype.ext ?_)
  have hx := congrArg Subtype.val (LinearMap.congr_fun h x)
  exact hx

section Pair

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Componentwise stability under the compact action gives componentwise stability under
`π X` for a tangent vector `X`, when `π X` differentiates `ρ` along the tangent curve. -/
theorem isPiStable_of_isTangent
    (hderiv : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π X v)) 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → V))
    (hW : ∀ k, IsPiStable (ρ k) W) {γ : ℝ → K} {X : L} (hγ : P.IsTangent γ X) :
    IsPiStable (π X) W := by
  intro w hw
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro μ hμ
  have hμW : ∀ x ∈ W, μ x = 0 := (Submodule.mem_dualAnnihilator μ).mp hμ
  have hsplit : ∀ x : ι → V,
      μ x = ∑ i, (μ ∘ₗ LinearMap.single ℂ (fun _ : ι => V) i) (x i) := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    rfl
  have hd : HasDerivAt
      (fun t => ∑ i, (μ ∘ₗ LinearMap.single ℂ (fun _ : ι => V) i) (ρ (γ t) (w i)))
      (∑ i, (μ ∘ₗ LinearMap.single ℂ (fun _ : ι => V) i) (π X (w i))) 0 :=
    HasDerivAt.fun_sum fun i _ => hderiv γ X hγ (w i) _
  have hconst : (fun t => ∑ i, (μ ∘ₗ LinearMap.single ℂ (fun _ : ι => V) i)
      (ρ (γ t) (w i))) = fun _ => 0 := by
    funext t
    rw [← hsplit (fun i => ρ (γ t) (w i))]
    exact hμW _ (hW (γ t) w hw)
  rw [hconst] at hd
  rw [hsplit]
  exact hd.unique (hasDerivAt_const 0 0)

/-- For compatible pair data, componentwise stability under the compact action gives
componentwise stability under `π X` for every `X ∈ 𝔨`, the complex span of the tangent
vectors. -/
theorem isPiStable_of_mem_kAlgebra (hP : P.IsCompatible)
    (hderiv : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π X v)) 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → V))
    (hW : ∀ k, IsPiStable (ρ k) W) {X : L} (hX : X ∈ P.kAlgebra) :
    IsPiStable (π X) W := by
  have hspan := hP.kAlgebra_le_span_tangent X hX
  clear hX
  induction hspan using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨γ, hγ⟩ := hY
    exact isPiStable_of_isTangent P ρ π hderiv W hW hγ
  | zero =>
    rw [map_zero]
    exact IsPiStable.zero
  | add Y Z _ _ hY hZ =>
    rw [map_add]
    exact hY.add hZ
  | smul c Y _ hY =>
    intro w hw
    rw [map_smul]
    exact W.smul_mem c (hY w hw)

end Pair

end Langlands.Archimedean
