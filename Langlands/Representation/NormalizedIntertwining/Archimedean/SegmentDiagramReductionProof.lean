import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientSelf

/-!
# Proof of the reduction of the archimedean segment diagram
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Clearing three nonzero denominators in a cocycle identity. -/
theorem smul_eq_of_cocycle {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P]
    [Module ℂ P] {X Y : M →ₗ[ℂ] P} {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a • X = (b * c) • Y) : (c⁻¹ * b⁻¹) • X = a⁻¹ • Y := by
  have hX : X = (a⁻¹ * (b * c)) • Y := by
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [hX, smul_smul]
  congr 1
  field_simp

/-- Values of restricted presentations compose as the cocycle relation says. -/
theorem value_comp_of_restrictedCocycle (hC : RestrictedCocycleFor F S) {a : Fˣ} {N : ℕ}
    {B : BlockShape N} {π : Blocks F B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (σ σ' : Equiv.Perm (Fin B.length)) {κ : Type} [Fintype κ]
    (θ₀ : (κ → ℂ) → Fin B.length → ℂ)
    (Q₁ : MeromorphicFamily π (permutedBlocks σ π) (fun t => id (θ₀ t))
      (fun t => permutedParameter σ (θ₀ t)))
    (Q₂ : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π))
      (fun t => id (permutedParameter σ (θ₀ t)))
      (fun t => permutedParameter (B := permutedShape B σ) σ' (permutedParameter σ (θ₀ t))))
    (Q₃ : MeromorphicFamily π (permutedBlocks (σ' * σ) π) (fun t => id (θ₀ t))
      (fun t => permutedParameter (σ' * σ) (θ₀ t)))
    (h₁ : IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ₀ Q₁)
    (h₂ : IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := permutedShape B σ) σ' (permutedBlocks σ π))
      (fun t => permutedParameter σ (θ₀ t)) Q₂)
    (h₃ : IsRestrictedPresentation (IsNormalizedPresentation S a (σ' * σ) π) θ₀ Q₃)
    (t : κ → ℂ) (r₁ : Q₁.den t ≠ 0) (r₂ : Q₂.den t ≠ 0) (r₃ : Q₃.den t ≠ 0) :
    (Q₃.value t).1 = (Q₂.value t).1.comp (Q₁.value t).1 := by
  have hcoc := hC a N B π hπ σ σ' κ θ₀ Q₁ Q₂ Q₃ h₁ h₂ h₃ t
  have := smul_eq_of_cocycle r₃ r₁ r₂ hcoc
  simp only [MeromorphicFamily.value, Submodule.coe_smul, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul]
  rw [mul_comm (Q₁.den t)⁻¹]
  exact this.symm

set_option maxHeartbeats 4000000 in
theorem segmentDiagramFor_of_inputs (hU : UnitaryHolomorphyFor F S)
    (hC : RestrictedCocycleFor F S) (hR : SegmentRealizationFor F S)
    (hQ : SegmentQuotientFactorizationFor F S) (hA : SegmentDiagramAtPointFor F S) :
    SegmentDiagramFor F S := by
  intro c m n k π hπ ε hε hpres J hJ σ w' s
    S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₁ H₂ H₃ H₄ H₅ H₆ ha hb hc
  have hπia : ∀ i, (π i).IsIrreducibleAdmissible := fun i => (hπ i).1
  have hπ' : ∀ j, (π' j).IsIrreducibleAdmissible := fun j => hπia _
  obtain ⟨hH₂, E, he, hinj, hrange⟩ := hR c m n k π hπia J hJ w'
  obtain ⟨hrangeAt, hH₄s, hHNs⟩ := hA c m n k π hπ ε hε hpres J hJ σ w' s ha hb hc
  have hfac := hQ c m n k π hπia J hJ σ w' E he hinj hrange
  refine ⟨E, he, hinj, hrange, ?_⟩
  intro HN
  -- the parameter map `λ'` is entire
  have hlam' : Differentiable ℂ lam' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam', permutedParameter, segmentParameter]
    fun_prop
  -- MW Proposition I.10 for the blocks `π'` at `λ'(s)`
  have hI10 : ∀ τ : Equiv.Perm (Fin (permutedShape S₀ w'⁻¹).length),
      IsNormalizedHolomorphicAt S c τ π' (lam' s) ∧
        ∀ A, IsNormalizedValue S c τ π' (lam' s) A → A ≠ 0 := by
    intro τ
    refine hU c _ (permutedShape S₀ w'⁻¹) π' (fun j => ⟨hπ' j, (hπ _).2.1⟩) ε hε ?_ τ
      (lam' s) ha
    intro j
    obtain ⟨C, δ, v, hδ, hv, hP⟩ := hpres ((segmentPosition k).symm (w'⁻¹⁻¹ j)).1
    exact ⟨C, δ, v, hP, fun l => ⟨(hv l).1, (hv l).2, C.size l, 0, C.positive l,
      Nat.one_mul _, δ l, (hδ l).2.choose, (hδ l).1, (hδ l).2.choose_spec,
      isSegmentQuotient_self_zero (δ l) (hδ l).1 (C.positive l) (Nat.one_mul _)⟩⟩
  -- restricted values at `s` of the families of `π'` along `λ'`
  have hres : ∀ τ : Equiv.Perm (Fin (permutedShape S₀ w'⁻¹).length),
      ∃ Q, IsRestrictedPresentation (IsNormalizedPresentation S c τ π') lam' Q ∧
        Q.den s ≠ 0 ∧ Q.value s ≠ 0 := by
    intro τ
    obtain ⟨⟨P, hP, hreg⟩, hne⟩ := hI10 τ
    obtain ⟨Q, hQ', hQs, hval⟩ :=
      exists_restricted_regular (IsNormalizedPresentation S c τ π') lam' hlam' P hP s hreg
    exact ⟨Q, hQ', hQs, hval ▸ hne _ ⟨P, hP, hreg, rfl⟩⟩
  obtain ⟨Q₁, hQ₁, hQ₁s, -⟩ := hres w'
  obtain ⟨Q₃, hQ₃, hQ₃s, -⟩ := hres (w * w')
  obtain ⟨Q₅, hQ₅, hQ₅s, hQ₅ne⟩ := hres (σ * w * w')
  obtain ⟨P₂, hP₂, hP₂s⟩ := hH₂ s
  obtain ⟨P₄, hP₄, hP₄s⟩ := hH₄s
  have hHN := hHNs E he hinj hrange
  -- part (i)
  have hpart₁ : ∀ t (A₁ A₂ A₃ : _), IsValueAt H₁ t A₁ → IsValueAt H₂ t A₂ →
      IsValueAt H₃ t A₃ → A₃.1 = A₂.1.comp A₁.1 := by
    rintro t A₁ A₂ A₃ ⟨P₁, hP₁, r₁, rfl⟩ ⟨P₂, hP₂, r₂, rfl⟩ ⟨P₃, hP₃, r₃, rfl⟩
    exact value_comp_of_restrictedCocycle hC hπ' w' w lam' P₁ P₂ P₃ hP₁ hP₂ hP₃ t r₁ r₂ r₃
  have hpart₂ : ∀ t (A₁ A₄ A₅ : _), IsValueAt H₁ t A₁ → IsValueAt H₄ t A₄ →
      IsValueAt H₅ t A₅ → A₅.1 = A₄.1.comp A₁.1 := by
    rintro t A₁ A₄ A₅ ⟨P₁, hP₁, r₁, rfl⟩ ⟨P₄, hP₄, r₄, rfl⟩ ⟨P₅, hP₅, r₅, rfl⟩
    exact value_comp_of_restrictedCocycle hC hπ' w' (σ * w) lam' P₁ P₄ P₅ hP₁ hP₄ hP₅ t r₁ r₄
      r₅
  refine ⟨fun t _ h₂ _ h₄ _ hN A₁ A₂ A₃ A₄ A₅ Aσ hA₁ hA₂ hA₃ hA₄ hA₅ hAσ =>
    ⟨fun f => by rw [hpart₁ t A₁ A₂ A₃ hA₁ hA₂ hA₃]; rfl,
     fun f => by rw [hpart₂ t A₁ A₄ A₅ hA₁ hA₄ hA₅]; rfl,
     fun f h heq => hfac t h₂ h₄ hN A₂ A₄ Aσ hA₂ hA₄ hAσ f h heq⟩,
    ⟨Q₁, hQ₁, hQ₁s⟩, ⟨P₂, hP₂, hP₂s⟩, ⟨Q₃, hQ₃, hQ₃s⟩, ⟨P₄, hP₄, hP₄s⟩, ⟨Q₅, hQ₅, hQ₅s⟩, hHN,
    fun A₃ Aσ hA₃ hAσ => ⟨?_, ?_, ?_⟩⟩
  · intro f
    obtain ⟨g, hg⟩ := (hrangeAt (P₂.value s) A₃ ⟨P₂, hP₂, hP₂s, rfl⟩ hA₃).1 f
    have hmem : (P₂.value s).1 g ∈ LinearMap.range (E s).1 := by
      rw [hrange s _ ⟨P₂, hP₂, hP₂s, rfl⟩]
      exact ⟨g, rfl⟩
    obtain ⟨h, hh⟩ := hmem
    exact ⟨h, by rw [hh]; exact hg⟩
  · intro h
    have hmem : (E s).1 h ∈ LinearMap.range (P₂.value s).1 := by
      rw [← hrange s _ ⟨P₂, hP₂, hP₂s, rfl⟩]
      exact ⟨h, rfl⟩
    obtain ⟨g, hg⟩ := hmem
    obtain ⟨f, hf⟩ := (hrangeAt (P₂.value s) A₃ ⟨P₂, hP₂, hP₂s, rfl⟩ hA₃).2 g
    exact ⟨f, by rw [← hg]; exact hf⟩
  · intro hzero
    apply hQ₅ne
    have hA₄zero : (P₄.value s).1 = 0 := by
      ext f g
      have hmem : (P₂.value s).1 f ∈ LinearMap.range (E s).1 := by
        rw [hrange s _ ⟨P₂, hP₂, hP₂s, rfl⟩]
        exact ⟨f, rfl⟩
      obtain ⟨h, hh⟩ := hmem
      have := hfac s ⟨P₂, hP₂, hP₂s⟩ ⟨P₄, hP₄, hP₄s⟩ hHN (P₂.value s) (P₄.value s) Aσ
        ⟨P₂, hP₂, hP₂s, rfl⟩ ⟨P₄, hP₄, hP₄s, rfl⟩ hAσ f h (by rw [hh])
      rw [hzero] at this
      exact (congrFun this g).symm
    apply Subtype.ext
    rw [hpart₂ s (Q₁.value s) (P₄.value s) (Q₅.value s) ⟨Q₁, hQ₁, hQ₁s, rfl⟩
      ⟨P₄, hP₄, hP₄s, rfl⟩ ⟨Q₅, hQ₅, hQ₅s, rfl⟩, hA₄zero]
    rfl

/-- MW §I.11, Proposition, for `GL_N(ℝ)` and `GL_N(ℂ)`, follows from MW Proposition I.10 and
the four inputs of the reduction statement. -/
theorem segmentDiagramReduction : SegmentDiagramReductionStatement :=
  fun hU hC hR hQ hA =>
    ⟨segmentDiagramFor_of_inputs hU.1 hC.1 hR.1 hQ.1 hA.1,
      segmentDiagramFor_of_inputs hU.2 hC.2 hR.2 hQ.2 hA.2⟩

end Langlands.NormalizedIntertwining.Archimedean
