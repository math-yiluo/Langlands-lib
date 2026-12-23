import Langlands.Endoscopy.CoTempered.MixedCharacterFamily

/-! # Adjoining a GL pair away from the mixed string -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MixedReplacement
universe w v g r

/-- Away from the mixed string the original case (4c) persists after adding
both copies of the GL block. The even derivative and ascent then produce a
tempered label with the enlarged base and unchanged value at that block. -/
def MixedEnlargementFamilyStatement : Prop :=
  MixedReplacementStatement.{w} → MixedCharacterFamilyStatement.{w,v,g,r} →
  ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (C : StarChain φ p) (dual : W → W) (gl : W × ℕ+)
    (hρ : dual C.ρ = C.ρ) (hg : dual gl.1 = gl.1)
    (S : DerivativeSystem.{w,v} W) (σ ξ : S.Rep),
    C.CaseC → (gl.1 ≠ C.ρ ∨ gl.2.val < C.d) →
    (∀ z ∈ φ, 0 < z.2 ∧ dual z.1 = z.1) →
    S.param σ = φ → (∀ c e, (c,e) ∈ φ → p c e = S.cotValue σ c e) →
    S.param ξ = φ + Multiset.replicate 2 (gl.1,gl.2.val) →
    (∀ c e, (c,e) ∈ φ → S.gen ξ c e = S.gen σ c e) → S.Criterion →
    ∃ B : StarChain (φ + Multiset.replicate 2 (gl.1,gl.2.val)) (S.cotValue ξ),
      B.ρ = C.ρ ∧ B.d = C.d ∧ B.t = C.t ∧ B.m = C.m ∧ B.CaseC ∧
      ∀ D : B.EvenFamilyData.{w,v,g,r} S, D.Rule ξ → S.deriv C.ρ C.d ξ = none ∧
        ∃ π τ : S.Rep, D.Tail ξ π ∧ B.ascendTail S π = some τ ∧
          S.param τ = natBlocks (C.mixed dual gl hρ hg).blocks.base +
            Multiset.replicate 2 (gl.1,gl.2.val) ∧
          S.gen τ gl.1 gl.2.val = S.gen ξ gl.1 gl.2.val

#check MixedEnlargementFamilyStatement
end Langlands.Endoscopy.CoTempered
