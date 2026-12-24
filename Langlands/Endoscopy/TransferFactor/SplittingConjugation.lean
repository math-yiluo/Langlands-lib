import Langlands.Endoscopy.TransferFactor.SplittingChange

/-! # χ-data embeddings under conjugation of the Γ-splitting by a Γ-invariant element

Langlands–Shelstad (2.6.1): if the Γ-splitting `(j, x)` of the dual group is replaced by its
conjugate `(Int g ∘ j, Int g ∘ x)` under an element `g` of the dual group commuting with the
section `s₀`, then every χ-data embedding `ξ_T` (matrix part `c`) is replaced by `Int g ∘ ξ_T`.
-/

noncomputable section

open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor

section Conjugation

variable {W : Type*} [Group W] {Γ : Type*} [Group Γ] {q : W →* Γ}
  {X : Type*} [AddCommGroup X] {Y : Type*} [AddCommGroup Y]
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} {I : Type*} {n : ℕ}
  {grp : Subgroup (ComplexGL n × W)} {P : RootPairing I ℤ X Y}
  {j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x x' : I → Multiplicative ℂ →* ComplexGL n}
  {g : ComplexGL n}

omit [Group Γ] [AddCommGroup X] [AddCommGroup Y] in
theorem conj_mem_of_mem (hg : ((g, 1) : ComplexGL n × W) ∈ grp) {a : ComplexGL n}
    (ha : ((a, 1) : ComplexGL n × W) ∈ grp) :
    ((g * a * g⁻¹, 1) : ComplexGL n × W) ∈ grp := by
  have := grp.mul_mem (grp.mul_mem hg ha) (grp.inv_mem hg)
  simpa using this

omit [Group Γ] [AddCommGroup X] in
/-- A root homomorphism for `j` is carried by `Int g` to one for `Int g ∘ j`. -/
theorem IsDualRootHom.conj (hg : ((g, 1) : ComplexGL n × W) ∈ grp)
    (hj : ∀ t, j' t = g * j t * g⁻¹) {y : Y} {u : Multiplicative ℂ →* ComplexGL n}
    (hu : IsDualRootHom grp j y u) :
    IsDualRootHom grp j' y ((MulAut.conj g).toMonoidHom.comp u) := by
  refine ⟨fun c => conj_mem_of_mem hg (hu.1 c), fun t c => ?_⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, hj]
  rw [← hu.2 t c]
  group

omit [Group Γ] in
/-- A simple Tits element for `(j, x)` is carried by `Int g` to one for `(Int g ∘ j, Int g ∘ x)`. -/
theorem IsDualSimpleTitsElement.conj (hg : ((g, 1) : ComplexGL n × W) ∈ grp)
    (hj : ∀ t, j' t = g * j t * g⁻¹) {i : I} (hx : ∀ c, x' i c = g * x i c * g⁻¹)
    {m : ComplexGL n} (hm : IsDualSimpleTitsElement grp P j x i m) :
    IsDualSimpleTitsElement grp P j' x' i (g * m * g⁻¹) := by
  obtain ⟨u, hu, hmeq, hrefl⟩ := hm
  refine ⟨_, hu.conj hg hj, ?_, fun t => ?_⟩
  · rw [hmeq]
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, hx]
    group
  · rw [hj, hj]
    calc g * m * g⁻¹ * (g * j t * g⁻¹) * (g * m * g⁻¹)⁻¹ = g * (m * j t * m⁻¹) * g⁻¹ := by
          group
      _ = _ := by rw [hrefl t]

omit [Group Γ] in
/-- A Tits representative for `(j, x)` is carried by `Int g` to one for
`(Int g ∘ j, Int g ∘ x)`. -/
theorem IsDualTitsElement.conj {b : P.Base} (hg : ((g, 1) : ComplexGL n × W) ∈ grp)
    (hj : ∀ t, j' t = g * j t * g⁻¹) (hx : ∀ i ∈ b.support, ∀ c, x' i c = g * x i c * g⁻¹)
    {ω : P.weylGroup} {m : ComplexGL n} (hm : IsDualTitsElement grp P b j x ω m) :
    IsDualTitsElement grp P b j' x' ω (g * m * g⁻¹) := by
  obtain ⟨l, ms, hl, hmin, hf, rfl⟩ := hm
  refine ⟨l, ms.map (MulAut.conj g), hl, hmin, ?_, ?_⟩
  · rw [List.forall₂_map_right_iff]
    refine ((List.forall₂_and_left (p := fun i : I => i ∈ b.support) _ _).mpr ⟨?_, hf⟩).imp
      fun i m' h => h.2.conj hg hj (hx i h.1)
    intro i hi
    simp only [List.mem_flatMap, List.bind_eq_flatMap, List.pure_def, List.mem_singleton] at hi
    obtain ⟨a, -, rfl⟩ := hi
    exact a.2
  · rw [← map_list_prod, MulAut.conj_apply]

/-- The Weyl element `ω_T(σ)` with Tits representative `m` for `(j, x, s₀)` gives the
representative `g m g⁻¹` for `(Int g ∘ j, Int g ∘ x, s₀)` when `g` commutes with `s₀`. -/
theorem IsGaloisWeylTwist.conj {b : P.Base} {s₀ : W → ComplexGL n}
    (hg : ((g, 1) : ComplexGL n × W) ∈ grp) (hj : ∀ t, j' t = g * j t * g⁻¹)
    (hx : ∀ i ∈ b.support, ∀ c, x' i c = g * x i c * g⁻¹) (hs : ∀ w, g * s₀ w = s₀ w * g)
    {w : W} {ω : P.weylGroup} {m : ComplexGL n}
    (h : IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m) :
    IsGaloisWeylTwist grp P b ρY q j' x' s₀ w ω (g * m * g⁻¹) := by
  refine ⟨h.1.conj hg hj hx, fun t => ?_⟩
  have hinv : g⁻¹ * (s₀ w)⁻¹ = (s₀ w)⁻¹ * g⁻¹ := by
    rw [← mul_inv_rev, ← hs w, mul_inv_rev]
  have e2 : s₀ w * (g * j t * g⁻¹) * (s₀ w)⁻¹ = g * (s₀ w * j t * (s₀ w)⁻¹) * g⁻¹ := by
    calc s₀ w * (g * j t * g⁻¹) * (s₀ w)⁻¹ = s₀ w * g * j t * (g⁻¹ * (s₀ w)⁻¹) := by group
      _ = g * s₀ w * j t * ((s₀ w)⁻¹ * g⁻¹) := by rw [← hs w, hinv]
      _ = g * (s₀ w * j t * (s₀ w)⁻¹) * g⁻¹ := by group
  rw [hj, hj, e2]
  calc g * m * g⁻¹ * (g * (s₀ w * j t * (s₀ w)⁻¹) * g⁻¹) * (g * m * g⁻¹)⁻¹ =
      g * (m * (s₀ w * j t * (s₀ w)⁻¹) * m⁻¹) * g⁻¹ := by group
    _ = _ := by rw [h.2 t]

/-- Langlands–Shelstad (2.6.1): a χ-data embedding for the Γ-splitting `(j, x, s₀)` is carried by
`Int g`, for `g` in the dual group commuting with `s₀`, to a χ-data embedding for the conjugate
Γ-splitting `(Int g ∘ j, Int g ∘ x, s₀)`, with the same χ-data and the same base. -/
theorem IsChiEmbedding.conj [Fintype I] {b : P.Base} {χ : X → W → ℂˣ}
    {s₀ c : W → ComplexGL n}
    (hg : ((g, 1) : ComplexGL n × W) ∈ grp) (hj : ∀ t, j' t = g * j t * g⁻¹)
    (hx : ∀ i ∈ b.support, ∀ c, x' i c = g * x i c * g⁻¹) (hs : ∀ w, g * s₀ w = s₀ w * g)
    (h : IsChiEmbedding grp P b ρX ρY q χ j x s₀ c) :
    IsChiEmbedding grp P b ρX ρY q χ j' x' s₀ (fun w => g * c w * g⁻¹) := by
  obtain ⟨hχ, Λ, S, v₀, v₁, hch, h⟩ := h
  refine ⟨hχ, Λ, S, v₀, v₁, hch, fun w => ?_⟩
  obtain ⟨ω, m, hm, hc⟩ := h w
  refine ⟨ω, g * m * g⁻¹, hm.conj hg hj hx hs, ?_⟩
  have hs' : g * s₀ w * g⁻¹ = s₀ w := by rw [hs w]; group
  show g * c w * g⁻¹ = _
  rw [hc, hj]
  conv_rhs => rw [← hs']
  group

end Conjugation

end Langlands.Endoscopy.TransferFactor
