import Langlands.Stabilization.Descent.DescentVanishing

/-! # Character sums, extension and the three restrictions -/

namespace Langlands.Stabilization.Descent

universe u v w

/-- A character of a finite group whose sum against a vector is nonzero is trivial. -/
private lemma trivial_of_sum_ne_zero {A : Type u} [Group A] [Fintype A]
    {E : Type w} [AddCommGroup E] [Module ℂ E] (χ : A →* ℂˣ) (z : E)
    (h : ∑ x, (χ x : ℂ) • z ≠ 0) (y : A) : χ y = 1 := by
  apply Units.ext
  apply smul_left_injective ℂ h
  change (χ y : ℂ) • (∑ x, (χ x : ℂ) • z) = (1 : ℂ) • (∑ x, (χ x : ℂ) • z)
  rw [one_smul, Finset.smul_sum]
  have he := Equiv.sum_comp (Equiv.mulLeft y) (fun x => (χ x : ℂ) • z)
  change ∑ x, (χ (y * x) : ℂ) • z = _ at he
  simpa only [map_mul, Units.val_mul, mul_smul] using he

/-- A nonzero double average forces the two characters to agree on the whole group. -/
private lemma agree_of_average_ne_zero {D : Type u} [Fintype D] {U : D → Type v}
    [∀ d, Group (U d)] [∀ d, Fintype (U d)] {E : Type w} [AddCommGroup E] [Module ℂ E]
    {a : ∀ d, U d → E} (z : D → E) {I : Type u} [Group I] {ω ωH : I →* ℂˣ}
    (M V : Subgroup I) (s : ∀ d, U d → I) (σ : ∀ d, U d →* ℂˣ)
    (hgen : ∀ d, M ⊔ V ⊔ Subgroup.closure (Set.range (s d)) = ⊤)
    (hM : ∀ x ∈ M, ω x = ωH x)
    (hV : ∀ x ∈ V, ∀ d, (ω x : ℂ) • z d = (ωH x : ℂ) • z d)
    (hσ : ∀ d u, σ d u = ω (s d u) / ωH (s d u))
    (ha : ∀ d u, a d u = (σ d u : ℂ) • z d)
    (h : descentAverage a ≠ 0) : ω = ωH := by
  unfold descentAverage at h
  obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hsum : ∑ u, (σ d u : ℂ) • z d ≠ 0 := by
    intro he
    apply hd
    simp only [ha, he, smul_zero]
  have hz : z d ≠ 0 := by
    intro he
    exact hsum (by simp [he])
  have htop : (⊤ : Subgroup I) ≤ ω.eqLocus ωH := by
    rw [← hgen d]
    refine sup_le (sup_le (fun {x} hx => hM x hx) ?_) ((Subgroup.closure_le _).mpr ?_)
    · intro x hx
      exact Units.ext (smul_left_injective ℂ hz (hV x hx d))
    · rintro _ ⟨u, rfl⟩
      exact div_eq_one.mp ((hσ d u).symm.trans (trivial_of_sum_ne_zero (σ d) _ hsum u))
  exact MonoidHom.ext fun x => htop (Subgroup.mem_top x)

/-- The nonvanishing criterion and its contrapositive for an empty parameter set. -/
theorem descentVanishing : DescentVanishingStatement := by
  intro D _ U _ _ E _ _ a z z₀ I _ ω ωH M V s σ hgen hM hV hσ ha A _ _ e T Q _ _ _ _ _ _
    qInf q₀ Q₁ Q₂ Q₃ _ _ _ i₁ i₂ i₃ ω₁ ω₂ hex hopen hη P J dual p hdual hp
  refine (fun h => ⟨h, fun hJ => by
    by_contra hne
    obtain ⟨j, _⟩ := (h hne).2.2
    exact hJ.false j⟩) ?_
  intro h
  have hw := agree_of_average_ne_zero z M V s σ hgen hM hV hσ ha h
  obtain ⟨η, h₁, h₂, h₃, hz⟩ := hη hw
  have heq : descentAverage a = ∑ d, z d := by
    apply Finset.sum_congr rfl
    intro d _
    have ht (u : U d) : σ d u = 1 := by rw [hσ, hw, div_self']
    have hcard : (Nat.card (U d) : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := U d)).ne'
    simp only [ha, ht, Units.val_one, one_smul, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.card_eq_fintype_card, inv_smul_smul₀ hcard]
  let χ := η.toMonoidHom.comp qInf
  have hsum : ∑ x, ((χ⁻¹) x : ℂ) • z₀ ≠ 0 := by
    rw [← e.sum_comp (fun x => ((χ⁻¹) x : ℂ) • z₀)]
    rw [heq] at h
    change ∑ d, (↑((η (qInf (e d)))⁻¹) : ℂ) • z₀ ≠ 0
    simpa only [hz, Units.val_inv_eq_inv_val] using h
  have htriv (x : A) : η (qInf x) = 1 :=
    inv_eq_one.mp (trivial_of_sum_ne_zero χ⁻¹ _ hsum x)
  have hker : q₀.toMonoidHom.ker ≤ η.toMonoidHom.ker := by
    rw [← hex]
    rintro _ ⟨x, rfl⟩
    exact htriv x
  obtain ⟨ψ, hψ⟩ := Langlands.Topology.exists_continuous_complex_character_of_open_map
    q₀ hopen η hker
  obtain ⟨b, rfl⟩ := hdual ψ
  have hcomp : (dual b).toMonoidHom.comp q₀.toMonoidHom = η.toMonoidHom :=
    congrArg ContinuousMonoidHom.toMonoidHom hψ
  rw [← hcomp] at h₁ h₂ h₃
  obtain ⟨j, rfl⟩ := hp b h₁ h₂ h₃
  exact ⟨hw, fun d => by simp [hz, htriv], j, h₁, h₂, h₃⟩

end Langlands.Stabilization.Descent
