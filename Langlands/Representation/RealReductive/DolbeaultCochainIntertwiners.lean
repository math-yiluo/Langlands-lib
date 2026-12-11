import Langlands.Representation.RealReductive.IndexRepresentation
import Langlands.Representation.Archimedean.DolbeaultComplex
import Langlands.Representation.Archimedean.ExteriorPowerDerivation

/-!
# Dolbeault cochains as `K`-intertwiners

For a Harish-Chandra pair `(K, 𝔤)` with a Hermitian grading, a Dolbeault cochain
`c : (𝔭⁻)^q → Hom(E, V)` is the same as a linear map `ĉ : Λ^q 𝔭⁻ ⊗ E → V`
(`HermitianGrading.cochainEquiv`). Its `K`-condition says that `ĉ` intertwines
`τ_q = Λ^q Ad|_{𝔭⁻} ⊗ σ_K` with `ρ` (`HermitianGrading.indexIntertwiners`). For compatible pair
data and actions whose derivatives along tangent curves are `π` and `σ`, the `𝔨`-condition
follows from the `K`-condition by differentiation, so the Dolbeault cochains are exactly the
`K`-intertwiners (`HermitianGrading.mem_dolbeaultCochains_iff_cochainEquiv_mem_indexIntertwiners`,
`HermitianGrading.dolbeaultCochainsEquiv`).
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.HermitianGrading

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (Hg : HermitianGrading P)
  {V : Type*} [AddCommGroup V] [Module ℂ V] {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Alternating `q`-linear maps `(𝔭⁻)^q → Hom(E, V)` are linear maps `Λ^q 𝔭⁻ ⊗ E → V`. -/
def cochainEquiv (q : ℕ) :
    (Hg.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) ≃ₗ[ℂ] (⋀[ℂ]^q Hg.minus ⊗[ℂ] E →ₗ[ℂ] V) :=
  exteriorPower.alternatingMapLinearEquiv.trans
    (TensorProduct.lift.equiv (RingHom.id ℂ) (⋀[ℂ]^q Hg.minus) E V)

theorem cochainEquiv_apply (q : ℕ) (c : Hg.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (Y : Fin q → Hg.minus) (e : E) :
    Hg.cochainEquiv q c (exteriorPower.ιMulti ℂ q Y ⊗ₜ[ℂ] e) = c Y e := by
  simp [cochainEquiv]

/-- The `K`-intertwiners from `τ_q = Λ^q Ad|_{𝔭⁻} ⊗ σ_K` to `ρ`. -/
def indexIntertwiners (ρ : Representation ℂ K V) (σK : Representation ℂ K E) (q : ℕ) :
    Submodule ℂ (⋀[ℂ]^q Hg.minus ⊗[ℂ] E →ₗ[ℂ] V) where
  carrier := {f | ∀ k : K, f ∘ₗ Hg.indexRep σK q k = ρ k ∘ₗ f}
  zero_mem' := fun k => by simp
  add_mem' {f g} hf hg k := by
    rw [LinearMap.add_comp, LinearMap.comp_add, hf k, hg k]
  smul_mem' a f hf k := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf k]

theorem mem_indexIntertwiners_iff (ρ : Representation ℂ K V) (σK : Representation ℂ K E)
    (q : ℕ) (f : ⋀[ℂ]^q Hg.minus ⊗[ℂ] E →ₗ[ℂ] V) :
    f ∈ Hg.indexIntertwiners ρ σK q ↔ ∀ k : K, f ∘ₗ Hg.indexRep σK q k = ρ k ∘ₗ f :=
  Iff.rfl

/-- `ĉ` intertwines `τ_q` with `ρ` exactly when `c` satisfies the `K`-condition of the
Dolbeault cochains. -/
theorem cochainEquiv_mem_indexIntertwiners_iff (ρ : Representation ℂ K V)
    (σK : Representation ℂ K E) (q : ℕ) (c : Hg.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    Hg.cochainEquiv q c ∈ Hg.indexIntertwiners ρ σK q ↔
      ∀ (k : K) (Y : Fin q → Hg.minus) (e : E),
        c (fun j => Hg.minusAd k (Y j)) (σK k e) = ρ k (c Y e) := by
  have key : ∀ (k : K) (Y : Fin q → Hg.minus) (e : E),
      (Hg.cochainEquiv q c ∘ₗ Hg.indexRep σK q k) (exteriorPower.ιMulti ℂ q Y ⊗ₜ[ℂ] e) =
        c (fun j => Hg.minusAd k (Y j)) (σK k e) := fun k Y e => by
    rw [LinearMap.comp_apply, indexRep_apply, TensorProduct.map_tmul,
      exteriorPower.map_apply_ιMulti, cochainEquiv_apply]
    rfl
  constructor
  · intro h k Y e
    rw [← key, h k, LinearMap.comp_apply, cochainEquiv_apply]
  · intro h k
    refine TensorProduct.ext (exteriorPower.linearMap_ext ?_)
    ext Y e
    change (Hg.cochainEquiv q c ∘ₗ Hg.indexRep σK q k) (exteriorPower.ιMulti ℂ q Y ⊗ₜ[ℂ] e) =
      (ρ k ∘ₗ Hg.cochainEquiv q c) (exteriorPower.ιMulti ℂ q Y ⊗ₜ[ℂ] e)
    rw [key k Y e, h k Y e, LinearMap.comp_apply, cochainEquiv_apply]

section Derivative

/-- Along a tangent curve `γ` with tangent vector `X ∈ 𝔨`, the coefficients of
`Ad(γ(t))|_{𝔭⁻}` have derivative the coefficients of `ad(X)|_{𝔭⁻}` at `0`. -/
theorem hasDerivAt_minusAd (hP : P.IsCompatible) (γ : ℝ → K) (X : P.kAlgebra)
    (hγ : P.IsTangent γ (X : L)) (Y : Hg.minus) (μ : Module.Dual ℂ Hg.minus) :
    HasDerivAt (fun t => μ (Hg.minusAd (γ t) Y)) (μ (Hg.minusBracket X Y)) 0 := by
  obtain ⟨g, hg⟩ := Hg.minus.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have e1 : ∀ Z : Hg.minus, (μ ∘ₗ g) (Z : L) = μ Z := fun Z => by
    rw [LinearMap.comp_apply]
    exact congrArg μ (LinearMap.congr_fun hg Z)
  have h := hP.hasDerivAt_ad γ X hγ Y (μ ∘ₗ g)
  rw [← coe_minusBracket_apply, e1] at h
  have hfun : (fun t => μ (Hg.minusAd (γ t) Y)) = fun t => (μ ∘ₗ g) (P.ad (γ t) Y) :=
    funext fun t => by rw [← coe_minusAd_apply, e1]
  rw [hfun]
  exact h

variable [FiniteDimensional ℂ L] [FiniteDimensional ℂ E]

/-- **The `𝔨`-condition from the `K`-condition.** If the derivatives of `ρ` and `σ_K` along
tangent curves are `π` and `σ`, a `K`-equivariant alternating map `c : (𝔭⁻)^q → Hom(E, V)`
satisfies `π(X) c(Y)(e) = Σ_j c(Y₁, …, [X, Y_j], …, Y_q)(e) + c(Y)(σ(X) e)` for `X ∈ 𝔨`. -/
theorem kCondition_of_kEquivariant (hP : P.IsCompatible) (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σK : Representation ℂ K E)
    (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hρ : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π X v)) 0)
    (hσ : ∀ (γ : ℝ → K) (X : P.kAlgebra), P.IsTangent γ (X : L) → ∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (σK (γ t) e)) (ℓ (σ X e)) 0)
    {q : ℕ} (c : Hg.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (hc : ∀ (k : K) (Y : Fin q → Hg.minus) (e : E),
      c (fun j => Hg.minusAd k (Y j)) (σK k e) = ρ k (c Y e))
    (X : P.kAlgebra) (Y : Fin q → Hg.minus) (e : E) :
    π (X : L) (c Y e) =
      argumentDerivation (Hg.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e) := by
  have hle : Submodule.span ℂ {Y : L | ∃ γ : ℝ → K, P.IsTangent γ Y} ≤
      P.kAlgebra.toSubmodule := hP.span_tangent.le
  suffices H : ∀ x ∈ Submodule.span ℂ {Y : L | ∃ γ : ℝ → K, P.IsTangent γ Y},
      ∀ hx : x ∈ P.kAlgebra, π x (c Y e) =
        argumentDerivation (Hg.minusBracket ⟨x, hx⟩) (fun Y' => c Y' e) Y +
          c Y (σ ⟨x, hx⟩ e) from
    H X (hP.kAlgebra_le_span_tangent X X.2) X.2
  intro x hx'
  induction hx' using Submodule.span_induction with
  | mem x hxt =>
    intro hx
    obtain ⟨γ, hγ⟩ := hxt
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    rw [map_sub, sub_eq_zero]
    let b := Module.finBasis ℂ E
    let Φ : Fin (Module.finrank ℂ E) → MultilinearMap ℂ (fun _ : Fin q => Hg.minus) ℂ :=
      fun m => ((ℓ ∘ₗ LinearMap.applyₗ (b m)).compAlternatingMap c).toMultilinearMap
    have hexp : ∀ (Y' : Fin q → Hg.minus) (e' : E),
        ℓ (c Y' e') = ∑ m, b.coord m e' * Φ m Y' := by
      intro Y' e'
      calc ℓ (c Y' e') = ℓ (c Y' (∑ m, b.repr e' m • b m)) := by rw [b.sum_repr]
        _ = ∑ m, b.coord m e' * Φ m Y' := by
          simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
          rfl
    have hγ0 : γ 0 = 1 := hP.tangent_zero γ x hγ
    have hy0 : (fun j => Hg.minusAd (γ 0) (Y j)) = Y := by
      funext j
      rw [hγ0, minusAd_one]
      rfl
    have hD : HasDerivAt
        (fun t => ∑ m, b.coord m (σK (γ t) e) * Φ m (fun j => Hg.minusAd (γ t) (Y j)))
        (∑ m, (b.coord m (σ ⟨x, hx⟩ e) * Φ m Y + b.coord m e *
          ∑ i, Φ m (Function.update Y i (Hg.minusBracket ⟨x, hx⟩ (Y i))))) 0 := by
      apply HasDerivAt.fun_sum
      intro m _
      have h1 := hσ γ ⟨x, hx⟩ hγ e (b.coord m)
      have h2 := hasDerivAt_multilinear_of_weak (Φ m) (fun t j => Hg.minusAd (γ t) (Y j))
        (fun j => Hg.minusBracket ⟨x, hx⟩ (Y j))
        (fun j μ => Hg.hasDerivAt_minusAd hP γ ⟨x, hx⟩ hγ (Y j) μ)
      beta_reduce at h2
      rw [hy0] at h2
      have h3 := h1.mul h2
      beta_reduce at h3
      simp only [hγ0, map_one, Module.End.one_apply, minusAd_one] at h3
      exact h3
    have hρ' := hρ γ x hγ (c Y e) ℓ
    have hf : (fun t => ℓ (ρ (γ t) (c Y e))) = fun t =>
        ∑ m, b.coord m (σK (γ t) e) * Φ m (fun j => Hg.minusAd (γ t) (Y j)) :=
      funext fun t => by rw [← hc, hexp]
    rw [hf] at hρ'
    rw [hρ'.unique hD, map_add, argumentDerivation_apply, map_sum, hexp Y (σ ⟨x, hx⟩ e),
      Finset.sum_add_distrib, add_comm]
    congr 1
    simp_rw [hexp _ e, Finset.mul_sum]
    exact Finset.sum_comm
  | zero =>
    intro hx
    have h0 : (⟨0, hx⟩ : P.kAlgebra) = 0 := rfl
    have hb : Hg.minusBracket 0 = 0 := LinearMap.ext fun Z => Subtype.ext (by
      simp [coe_minusBracket_apply])
    simp only [h0, hb, map_zero, LinearMap.zero_apply, add_zero, argumentDerivation_apply,
      LinearMap.zero_apply]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [c.map_update_zero, LinearMap.zero_apply]
  | add x y hx' hy' ihx ihy =>
    intro hxy
    have hx : x ∈ P.kAlgebra := hle hx'
    have hy : y ∈ P.kAlgebra := hle hy'
    have hs : (⟨x + y, hxy⟩ : P.kAlgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    have hb : Hg.minusBracket (⟨x, hx⟩ + ⟨y, hy⟩) =
        Hg.minusBracket ⟨x, hx⟩ + Hg.minusBracket ⟨y, hy⟩ :=
      LinearMap.ext fun Z => Subtype.ext (by simp [coe_minusBracket_apply, add_lie])
    rw [hs, hb, map_add π, LinearMap.add_apply, map_add σ, LinearMap.add_apply,
      ihx hx, ihy hy, map_add (c Y)]
    simp only [argumentDerivation_apply, LinearMap.add_apply, c.map_update_add,
      Finset.sum_add_distrib]
    abel
  | smul a x hx' ihx =>
    intro hax
    have hx : x ∈ P.kAlgebra := hle hx'
    have hs : (⟨a • x, hax⟩ : P.kAlgebra) = a • ⟨x, hx⟩ := rfl
    have hb : Hg.minusBracket (a • ⟨x, hx⟩) = a • Hg.minusBracket ⟨x, hx⟩ :=
      LinearMap.ext fun Z => Subtype.ext (by simp [coe_minusBracket_apply, smul_lie])
    rw [hs, hb, map_smul π, LinearMap.smul_apply, map_smul σ, LinearMap.smul_apply, ihx hx,
      smul_add, map_smul (c Y)]
    simp only [argumentDerivation_apply, LinearMap.smul_apply, c.map_update_smul,
      Finset.smul_sum]

/-- **Dolbeault cochains are `K`-intertwiners.** Under the hypotheses of
`kCondition_of_kEquivariant`, `c` is a Dolbeault cochain exactly when `ĉ : Λ^q 𝔭⁻ ⊗ E → V`
intertwines `τ_q` with `ρ`. -/
theorem mem_dolbeaultCochains_iff_cochainEquiv_mem_indexIntertwiners (hP : P.IsCompatible) (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σK : Representation ℂ K E)
    (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hρ : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π X v)) 0)
    (hσ : ∀ (γ : ℝ → K) (X : P.kAlgebra), P.IsTangent γ (X : L) → ∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (σK (γ t) e)) (ℓ (σ X e)) 0)
    (q : ℕ) (c : Hg.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    c ∈ Hg.dolbeaultCochains ρ π σK σ q ↔
      Hg.cochainEquiv q c ∈ Hg.indexIntertwiners ρ σK q := by
  rw [cochainEquiv_mem_indexIntertwiners_iff]
  refine ⟨fun h => h.2, fun h => ⟨fun X Y e => ?_, h⟩⟩
  exact Hg.kCondition_of_kEquivariant hP ρ π σK σ hρ hσ c h X Y e

/-- **Dolbeault cochains as `K`-intertwiners**: `C^q(V; E) ≃ Hom_K(Λ^q 𝔭⁻ ⊗ E, V)`, under
the hypotheses of `kCondition_of_kEquivariant`. -/
def dolbeaultCochainsEquiv (hP : P.IsCompatible) (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σK : Representation ℂ K E)
    (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hρ : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π X v)) 0)
    (hσ : ∀ (γ : ℝ → K) (X : P.kAlgebra), P.IsTangent γ (X : L) → ∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (σK (γ t) e)) (ℓ (σ X e)) 0)
    (q : ℕ) :
    Hg.dolbeaultCochains ρ π σK σ q ≃ₗ[ℂ] Hg.indexIntertwiners ρ σK q :=
  LinearEquiv.ofSubmodules (Hg.cochainEquiv q) _ _ (by
    ext f
    rw [Submodule.mem_map_equiv, mem_dolbeaultCochains_iff_cochainEquiv_mem_indexIntertwiners Hg hP ρ π σK σ hρ hσ,
      LinearEquiv.apply_symm_apply])

/-- The dimensions agree: `dim C^q(V; E) = dim Hom_K(Λ^q 𝔭⁻ ⊗ E, V)`. -/
theorem finrank_dolbeaultCochains (hP : P.IsCompatible) (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σK : Representation ℂ K E)
    (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hρ : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π X v)) 0)
    (hσ : ∀ (γ : ℝ → K) (X : P.kAlgebra), P.IsTangent γ (X : L) → ∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (σK (γ t) e)) (ℓ (σ X e)) 0)
    (q : ℕ) :
    Module.finrank ℂ (Hg.dolbeaultCochains ρ π σK σ q) =
      Module.finrank ℂ (Hg.indexIntertwiners ρ σK q) :=
  (Hg.dolbeaultCochainsEquiv hP ρ π σK σ hρ hσ q).finrank_eq

end Derivative

end Langlands.Archimedean.HermitianGrading
