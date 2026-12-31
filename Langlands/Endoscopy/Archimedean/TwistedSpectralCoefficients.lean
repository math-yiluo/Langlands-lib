import Langlands.Endoscopy.Archimedean.TwistedTransferRows

/-! # Finite spectral expansions uniform in the twist -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Archimedean
open SpectralChamber PW PW.Levi PW.Levi.Characters InfinitesimalBlocks

universe u v w a b c d e r l t x

namespace PW.Levi.Characters

variable {X : Type x} {L : Type l} (C : L → Characters.{x,b,c,d,a} X)
  {E : Type t} [AddCommGroup E] [Module ℂ E] (Φ : E →ₗ[ℂ] Families (data C))

/-- One basis trace with a prescribed entire dependence of its twist on the
auxiliary unramified parameter. -/
structure TwistCoordinate (m : ℕ) where
  levi : L
  index : (C levi).Index
  p : Parameter m → Parameter (C levi).blocks.dim
  entire : Differentiable ℂ p

/-- Finite expansion at a single ambient spectral type, with the same
indices and scalar coefficients for every twist and every test. -/
def Expansion (q : X) {m : ℕ} (F : Parameter m → E → ℂ) : Prop :=
  ∃ k : TwistCoordinate C m →₀ ℂ,
    (∀ y ∈ k.support, types C y.levi y.index = q) ∧
    ∀ z f, F z f = ∑ y ∈ k.support, k y * values (data C) (Φ f) ⟨y.levi, y.index, y.p z⟩

end PW.Levi.Characters

/-- An expansion gives entire rows and eigenspan membership pointwise.
Transferred twists admit such expansions by the center comparison. -/
def TwistedSpectralCoefficientsStatement : Prop :=
  (∀ {X : Type x} {L : Type l} (C : L → Characters.{x,b,c,d,a} X)
    {E : Type t} [AddCommGroup E] [Module ℂ E] (Φ : E →ₗ[ℂ] Families (data C))
    (q : X) (m : ℕ) (F : Parameter m → E → ℂ), Expansion C Φ q F →
      (∀ f, Differentiable ℂ (fun z => F z f)) ∧ ∀ z, F z ∈ eigenSpan C Φ q) ∧
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut} {ω : M →ₗ[ℝ] ℂ}
    (δ : M →ₗ[ℝ] ℂ) {L : Type l} (B : L → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω)
    (j : ∀ a, (B a).LocalType → SpectralType P θ), (∀ a, (B a).Labels δ (j a)) →
    ∀ {E : Type t} [AddCommGroup E] [Module ℂ E] (Φ : E →ₗ[ℂ] Families (data (family B j)))
      (q : SpectralType P θ) (m : ℕ), ∀ F ∈ twistSpan.{u,v,w,a,b,c,d,e,r,l,t} B j δ Φ q m,
      Expansion (family B j) Φ q F

end Langlands.Endoscopy.Archimedean
