import Langlands.BaseChange.Unitary.SimilitudeTwistedGramNorm

/-! Centralizer transport along an algebra conjugator of the ordered norm. -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

/-- An algebra conjugator of the norm, with matching multiplier, transports
centralizers even when the conjugator is not itself a similitude. -/
def SimilitudeGramCentralizerTransport : Prop :=
  ∀ {R A X : Type} [CommRing R] [Ring A] [Algebra R A] [Group X]
    (s : AlgebraInvolution R A) (i : X →* s.similitudes)
    (θ : s.similitudes →* s.similitudes) (T : Aˣ →* Aˣ) (S : Rˣ →* Rˣ) (l : ℕ),
    Function.Injective i → (∀ z, θ z = z ↔ z ∈ Set.range i) →
    (∀ z, s.underlyingUnit (θ z) = T (s.underlyingUnit z)) →
    (∀ z, s.multiplier (θ z) = S (s.multiplier z)) → (∀ z, θ^[l] z = z) →
    ∀ (x : X) (y : s.similitudes) (W : Aˣ),
    let a := s.underlyingUnit (i x)
    let n := similitudeOrderedNorm θ l y
    (∀ b c, Commute b a → Commute c a → Commute b c) →
    W⁻¹ * a * W = s.underlyingUnit n → s.multiplier n = s.multiplier (i x) →
    ∃ e : twistedCentralizer (MonoidHom.id _) x ≃* twistedCentralizer θ y,
      ∀ p, s.underlyingUnit (e p).val = W⁻¹ * s.underlyingUnit (i p.val) * W ∧
        s.multiplier (e p).val = s.multiplier (i p.val)

end Langlands.BaseChange.Unitary
