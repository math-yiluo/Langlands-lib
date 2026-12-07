import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentDiagramReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramReductionProof

/-!
# Proof of the reduction of the archimedean segment diagram for discrete series

See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 4000000 in
/-- MW §I.8, Lemma (ii), for discrete series, over one archimedean field, from its inputs. -/
theorem discreteSeriesSegmentDiagramFor_of_inputs (hD : DiscreteSeriesHolomorphyFor F S)
    (hC : RestrictedCocycleFor F S) (hR : DiscreteSeriesSegmentRealizationFor F S)
    (hQ : DiscreteSeriesSegmentQuotientFactorizationFor F S)
    (hA : DiscreteSeriesSegmentDiagramAtPointFor F S) :
    DiscreteSeriesSegmentDiagramFor F S := by
  intro c m n k π hπ x J hJ σ w' s
    μ S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₁ H₂ H₃ H₄ H₅ H₆ ha hb hc
  have hπ' : ∀ j, (π' j).IsIrreducibleAdmissible := fun j => (hπ _).1
  obtain ⟨hH₂, E, he, hinj, hrange⟩ := hR c m n k π hπ x J hJ w'
  obtain ⟨hrangeAt, hH₄s, hHNs⟩ := hA c m n k π hπ x J hJ σ w' s ha hb hc
  have hfac := hQ c m n k π hπ x J hJ σ w' E he hinj hrange
  refine ⟨E, he, hinj, hrange, ?_⟩
  intro HN
  -- the parameter map `λ'` is entire
  have hlam' : Differentiable ℂ lam' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam', μ, permutedParameter, segmentParameter]
    fun_prop
  -- MW Proposition I.10 for the discrete series blocks `π'` at `λ'(s)`
  have hI10 : ∀ τ : Equiv.Perm (Fin (permutedShape S₀ w'⁻¹).length),
      IsNormalizedHolomorphicAt S c τ π' (lam' s) ∧
        ∀ A, IsNormalizedValue S c τ π' (lam' s) A → A ≠ 0 :=
    fun τ => hD c _ (permutedShape S₀ w'⁻¹) π' (fun j => hπ _) τ (lam' s) ha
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

/-- MW §I.8, Lemma (ii), for discrete series, for `GL_N(ℝ)` and `GL_N(ℂ)`, follows from MW
Proposition I.10 for discrete series and the four other inputs of the reduction statement. -/
theorem discreteSeriesSegmentDiagramReduction : DiscreteSeriesSegmentDiagramReductionStatement :=
  fun hD hC hR hQ hA =>
    ⟨discreteSeriesSegmentDiagramFor_of_inputs hD.1 hC.1 hR.1 hQ.1 hA.1,
      discreteSeriesSegmentDiagramFor_of_inputs hD.2 hC.2 hR.2 hQ.2 hA.2⟩

end Langlands.NormalizedIntertwining.Archimedean
