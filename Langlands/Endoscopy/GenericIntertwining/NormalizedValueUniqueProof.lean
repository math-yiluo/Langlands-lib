import Langlands.Endoscopy.GenericIntertwining.NormalizedValueUniqueStatement

/-! # Proof of the uniqueness of normalized values

Two values `R₁, R₂` at `s₀` of the normalized family `r_s⁻¹ J_s` on `S`
(`SameLeviFamily.IsNormalizedValue`) agree on `S × S` when `G = Q.P K` for `Q ∈ S` and every
section lies in a flat family. For a section `f` of `I_Q(π_{s₀})`, choose a flat family `F_s`
with `F_{s₀} = f`. Near `s₀`, each holomorphic family `R'_{i,s}` sends `F_s` to a finite
combination `∑_j a_{ij}(s) h_{ij}(s)` of flat families with coefficients analytic at `s₀`; at
`k ∈ K` and after a linear form `ℓ` on `V`, this is the function
`ψ_i(s) = ∑_j a_{ij}(s) ℓ(h_{ij}(s₀)(k))`, continuous at `s₀`. Both `R'_{i,s}` equal
`r_s⁻¹ J_s` on the open sets `O_i`, and `s₀` lies in the closure of `O₁ ∩ O₂`
(`mem_closure_inter_of_subset_closure`), so `ψ₁ = ψ₂` frequently near `s₀` and hence
`ψ₁(s₀) = ψ₂(s₀)`. Linear forms separate the vectors of `V`, and a section of `I_{Q'}` is
determined by its values on `K` (`LeviParabolic.sections_ext_of_eval_eq`).
-/

noncomputable section

open Filter Topology

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- If `U₁, U₂` are neighbourhoods of `x` with `U_i ⊆ closure O_i` and `O₁` is open, then `x`
lies in the closure of `O₁ ∩ O₂`. -/
theorem mem_closure_inter_of_subset_closure {X : Type*} [TopologicalSpace X] {x : X}
    {U₁ U₂ O₁ O₂ : Set X} (hU₁ : U₁ ∈ 𝓝 x) (hU₂ : U₂ ∈ 𝓝 x) (hO₁ : IsOpen O₁)
    (h₁ : U₁ ⊆ closure O₁) (h₂ : U₂ ⊆ closure O₂) : x ∈ closure (O₁ ∩ O₂) := by
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp (inter_mem ht (inter_mem hU₁ hU₂))
  obtain ⟨y, hyW, hyO₁⟩ := mem_closure_iff.mp (h₁ (hWsub hxW).2.1) W hWo hxW
  obtain ⟨z, ⟨hzW, hzO₁⟩, hzO₂⟩ :=
    mem_closure_iff.mp (h₂ (hWsub hyW).2.2) (W ∩ O₁) (hWo.inter hO₁) ⟨hyW, hyO₁⟩
  exact ⟨z, (hWsub hzW).1, hzO₁, hzO₂⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A section of `I_Q(ρ)` is determined by its values on `K` when `G = Q.P K`. -/
theorem LeviParabolic.sections_ext_of_eval_eq {M : Subgroup G} (Q : LeviParabolic M)
    {K : Subgroup G} (hK : ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    {ρ : Representation ℂ M V} {v w : Q.toParabolic.sections ρ}
    (h : ∀ k ∈ K, Q.toParabolic.eval ρ v k = Q.toParabolic.eval ρ w k) : v = w := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨p, hp, k, hk, rfl⟩ := hK g
  have hv := v.1.property ⟨p, hp⟩ k
  have hw := w.1.property ⟨p, hp⟩ k
  have e : v.1.1 k = w.1.1 k := h k hk
  exact hv.trans ((congrArg _ e).trans hw.symm)

/-- Evaluation of a finite combination of sections. -/
theorem Parabolic.eval_sum_smul (D : Parabolic G) (ρ : Representation ℂ D.M V) {m : ℕ}
    (a : Fin m → ℂ) (h : Fin m → D.sections ρ) (g : G) :
    D.eval ρ (∑ i, a i • h i) g = ∑ i, a i • D.eval ρ (h i) g := by
  simp only [Parabolic.eval, Induction.eval, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply]

variable {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]

/-- **Uniqueness of normalized values on `S × S`.** Two values at `s₀` of the normalized
family agree on `S × S` when `G = Q.P K` and every section lies in a flat family. -/
theorem SameLeviFamily.IsNormalizedValue.eq_of_isNormalizedValue {M : Subgroup G}
    {K : Subgroup G} {S : Set (LeviParabolic M)} {π : Λ → Representation ℂ M V}
    {J : ∀ s, SameLeviFamily M (π s)} {r : Λ → LeviParabolic M → LeviParabolic M → ℂ}
    {s₀ : Λ} {R₁ R₂ : SameLeviFamily M (π s₀)}
    (h₁ : SameLeviFamily.IsNormalizedValue K S π J r s₀ R₁)
    (hK : ∀ Q ∈ S, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (hflat : ∀ Q ∈ S, Q.HasFlatExtensions K π)
    (h₂ : SameLeviFamily.IsNormalizedValue K S π J r s₀ R₂) :
    ∀ Q ∈ S, ∀ Q' ∈ S, R₁ Q Q' = R₂ Q Q' := by
  intro Q hQ Q' hQ'
  obtain ⟨R'₁, hhol₁, hval₁, U₁, hU₁, O₁, hO₁, -, hUO₁, hJ₁⟩ := h₁
  obtain ⟨R'₂, hhol₂, hval₂, U₂, hU₂, O₂, -, -, hUO₂, hJ₂⟩ := h₂
  have hcl := mem_closure_inter_of_subset_closure hU₁ hU₂ hO₁ hUO₁ hUO₂
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  obtain ⟨F, hF, hF₀⟩ := hflat Q hQ s₀ f
  obtain ⟨n₁, a₁, b₁, ha₁, hb₁, hev₁⟩ := hhol₁ Q hQ Q' hQ' F hF
  obtain ⟨n₂, a₂, b₂, ha₂, hb₂, hev₂⟩ := hhol₂ Q hQ Q' hQ' F hF
  apply LeviParabolic.sections_ext_of_eval_eq Q' (hK Q' hQ')
  intro k hk
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  have hψ : ∀ (m : ℕ) (a : Fin m → Λ → ℂ) (b : Fin m → ∀ s, Q'.toParabolic.sections (π s)),
      (∀ i, Q'.Flat K π (b i)) → ∀ s,
      ℓ (Q'.toParabolic.eval (π s) (∑ i, a i s • b i s) k) =
        ∑ i, a i s * ℓ (Q'.toParabolic.eval (π s₀) (b i s₀) k) := by
    intro m a b hb s
    rw [Parabolic.eval_sum_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hb i s s₀ k hk]
  set ψ₁ : Λ → ℂ := fun s => ∑ i, a₁ i s * ℓ (Q'.toParabolic.eval (π s₀) (b₁ i s₀) k)
    with hψ₁
  set ψ₂ : Λ → ℂ := fun s => ∑ i, a₂ i s * ℓ (Q'.toParabolic.eval (π s₀) (b₂ i s₀) k)
    with hψ₂
  have hc₁ : ContinuousAt ψ₁ s₀ :=
    (Finset.analyticAt_fun_sum _ fun i _ => (ha₁ i).mul analyticAt_const).continuousAt
  have hc₂ : ContinuousAt ψ₂ s₀ :=
    (Finset.analyticAt_fun_sum _ fun i _ => (ha₂ i).mul analyticAt_const).continuousAt
  have hfreq : ∃ᶠ s in 𝓝 s₀, ψ₁ s = ψ₂ s := by
    refine ((mem_closure_iff_frequently.mp hcl).and_eventually (hev₁.and hev₂)).mono ?_
    rintro s ⟨⟨hsO₁, hsO₂⟩, he₁, he₂⟩
    have hR : R'₁ s Q Q' = R'₂ s Q Q' := by
      rw [hJ₁ s hsO₁ Q hQ Q' hQ', hJ₂ s hsO₂ Q hQ Q' hQ']
    rw [hψ₁, hψ₂]
    dsimp only
    rw [← hψ n₁ a₁ b₁ hb₁ s, ← hψ n₂ a₂ b₂ hb₂ s, ← he₁, ← he₂, hR]
  have heq : ψ₁ s₀ = ψ₂ s₀ := tendsto_nhds_unique_of_frequently_eq hc₁ hc₂ hfreq
  have e₁ : R₁ Q Q' f = R'₁ s₀ Q Q' (F s₀) := by rw [hval₁ Q hQ Q' hQ', hF₀]
  have e₂ : R₂ Q Q' f = R'₂ s₀ Q Q' (F s₀) := by rw [hval₂ Q hQ Q' hQ', hF₀]
  change ℓ (Q'.toParabolic.eval (π s₀) (R₁ Q Q' f) k) =
    ℓ (Q'.toParabolic.eval (π s₀) (R₂ Q Q' f) k)
  rw [e₁, e₂, hev₁.self_of_nhds, hev₂.self_of_nhds, hψ n₁ a₁ b₁ hb₁ s₀,
    hψ n₂ a₂ b₂ hb₂ s₀]
  exact heq

/-- **Uniqueness of normalized values.** If `R` is a value at `s₀` of the normalized family on
`S`, then `SameLeviFamily.normalizedValue K S π J r s₀` agrees with `R` on `S × S`. -/
theorem normalizedValueUnique : NormalizedValueUniqueStatement.{u, v, w} := by
  intro G _ _ _ _ V _ _ Λ _ _ M K S π J r s₀ R hK hflat hR Q hQ Q' hQ'
  unfold SameLeviFamily.normalizedValue
  split_ifs with hex
  · simp only [SameLeviFamily.extendByZero, hQ, hQ', and_self, ↓reduceIte]
    exact hex.choose_spec.eq_of_isNormalizedValue hK hflat hR Q hQ Q' hQ'
  · exact absurd ⟨R, hR⟩ hex

end Langlands.Endoscopy.GenericIntertwining
