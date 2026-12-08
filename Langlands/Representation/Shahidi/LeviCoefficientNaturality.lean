import Langlands.Representation.Shahidi.LeviLocalCoefficient

/-! # Naturality of the Levi local coefficient

In the identity of Shahidi (1984), equation (0.3), the smooth weak integral
commutes with coefficient intertwiners. The Jacquet integrands pull back by
composition with the inducing functional. -/

noncomputable section

open MeasureTheory

namespace Langlands.Shahidi

open HarmonicAnalysis RankinSelberg

universe uF uG uV uW

variable {F : Type uF} [Field F] [TopologicalSpace F] [MeasurableSpace F]
variable {H : Type uG} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable {W : Type uW} [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ H V} {σ : Representation ℂ H W}
variable {m n : ℕ} {ψ : UnitaryAdditiveCharacter F}
variable {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F)}
variable {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F)}
variable {q : ℕ}

section Pullback

variable {ℓ ℓ' : W →ₗ[ℂ] ℂ}
variable {S : ℂ → Set (Langlands.GeneralLinear (m + 1 + (n + 1)) F → V)}
variable {S' : ℂ → Set (Langlands.GeneralLinear (m + 1 + (n + 1)) F → W)}

/-- The local coefficient descends along a map of the inducing representations
when the source and target forms are the pulled-back forms. The local
coefficient on the smaller family supplies weak integrability and a test with
nonzero Jacquet value. -/
theorem IsLeviLocalCoefficient.pullback
    (hcofinal : ∀ K : OpenSubgroup H, ∃ L : OpenSubgroup H, IsCompact (L : Set H) ∧ L ≤ K)
    (hσ : IsSmooth σ) (T : ρ.IntertwiningMap σ)
    (hmap : ∀ s f, f ∈ S s → T ∘ f ∈ S' s)
    {C C₀ : RatFunc ℂ}
    (h : IsLeviLocalCoefficient m n ψ σ ℓ ℓ' μ μJ μJ' q S' C)
    (h₀ : IsLeviLocalCoefficient m n ψ ρ (ℓ.comp T.toLinearMap) (ℓ'.comp T.toLinearMap)
      μ μJ μJ' q S C₀) :
    IsLeviLocalCoefficient m n ψ ρ (ℓ.comp T.toLinearMap) (ℓ'.comp T.toLinearMap)
      μ μJ μJ' q S C := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h₀
  refine ⟨max a b, fun s hs => ?_⟩
  obtain ⟨hden, _, hC⟩ := ha s ((le_max_left a b).trans_lt hs)
  obtain ⟨_, htest, hC₀⟩ := hb s ((le_max_right a b).trans_lt hs)
  refine ⟨hden, htest, fun f hf => ?_⟩
  obtain ⟨hc, B, z, z', hB, hz, hz', hEq⟩ := hC (T ∘ f) (hmap s f hf)
  obtain ⟨_, A, _, _, hA, _, _, _⟩ := hC₀ f hf
  have hTA : HasIntertwiningIntegral (m + 1) (n + 1) σ μ (T ∘ f) (T ∘ A) :=
    fun g => (hA g).map T
  obtain rfl := hB.unique hcofinal hσ hTA
  exact ⟨hc, A, z, z', hA, hz, hz', hEq⟩

end Pullback

end Langlands.Shahidi
