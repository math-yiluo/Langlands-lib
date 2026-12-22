import Langlands.Endoscopy.Rigid.Global.Admissible

/-! # Global vanishing for the global rigid band

Kaletha, *Global rigid inner forms*, Proposition 3.4.6.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u

/-- Vanishing of continuous `H¹(Γ,P)` on global geometric points. -/
def GlobalBandH1Vanishes {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) : Prop :=
  ∀ c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F),
    Continuous c → (∀ σ τ, c (σ * τ) = c σ * σ • c τ) →
    ∃ p : P ι (AlgebraicClosure F), ∀ σ, c σ = p⁻¹ * σ • p

/-- Every continuous global crossed homomorphism into the rigid band is
principal for a system of lifts admitting an exhaustive admissible tower. -/
def GlobalVanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (T : Tower F), T.Admissible ι → GlobalBandH1Vanishes ι

end Langlands.Endoscopy.Rigid.Global
