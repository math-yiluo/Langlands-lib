import Langlands.Endoscopy.CoTempered.MixedCharacter

/-! # The tempered character after the even derivative in a specified family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep

universe w v g r
namespace StarChain
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
  (C : StarChain φ p)

/-- The derivative of order `m - 1` and the standard modules for its potential tempered tails. -/
structure EvenFamilyData (S : DerivativeSystem.{w,v} W) where
  G : LocalGroup.{g}
  derivative : IrreducibleIsoClass.{0,g,r} ℂ G.X →₀ ℤ
  family : S.Rep → Prop
  standard : ∀ τ : {τ // family τ}, S.param τ.val = C.afterEven → StandardModule.{g,r} G.X

namespace EvenFamilyData
variable {C} {S : DerivativeSystem.{w,v} W} (D : C.EvenFamilyData.{w,v,g,r} S)

/-- The derivative consists of the single non-tempered quotient with tempered tail `τ`,
whose generator character is the restriction of that of `σ`. -/
def Tail (σ τ : S.Rep) : Prop :=
  ∃ h : S.param τ = C.afterEven,
    (∀ c e, (c,e) ∈ S.param τ → S.gen τ c e = S.gen σ c e) ∧
    ∃ hτ : D.family τ, ∃ z : LocalGroup.Irr.{g,r} D.G, ¬ D.G.Tempered z ∧
      z.val = (D.standard ⟨τ,hτ⟩ h).label ∧ D.derivative = Finsupp.single z.val 1

/-- Local instance of Theorem C.4.4(2), conditional on vanishing at full order. -/
def Rule (σ : S.Rep) : Prop :=
  1 < C.m → Even C.m → S.deriv C.ρ C.d σ = none → ∃ τ, D.Tail σ τ
end EvenFamilyData

end StarChain

/-- Case (4c) gives the tempered member at the end of the Jacquet calculation and its
character, conditional on the full derivative criterion and the even predecessor rule. -/
def MixedCharacterFamilyStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (C : StarChain φ p) (dual : W → W) (gl : W × ℕ+)
    (hρ : dual C.ρ = C.ρ) (hg : dual gl.1 = gl.1)
    (S : DerivativeSystem.{w,v} W) (σ : S.Rep) (D : C.EvenFamilyData.{w,v,g,r} S),
    (∀ z ∈ φ, 0 < z.2) → S.param σ = φ →
    (∀ c e, (c,e) ∈ φ → p c e = S.cotValue σ c e) →
    S.Criterion → D.Rule σ → C.CaseC →
    S.deriv C.ρ C.d σ = none ∧
    ∃ τ σ' : S.Rep, D.Tail σ τ ∧ C.ascendTail S τ = some σ' ∧
      S.param σ' = MixedReplacement.natBlocks (C.mixed dual gl hρ hg).blocks.base ∧
      ∀ c e, (c,e) ∈ S.param σ' →
        S.gen σ' c e = JacquetBlocks.shifted (S.gen σ) C.ρ (C.d + 2) C.t c e

end Langlands.Endoscopy.CoTempered
