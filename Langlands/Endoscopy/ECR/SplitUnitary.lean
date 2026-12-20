import Langlands.Endoscopy.ECR.EvenRestriction

/-! # Highest derivatives on the two branches of a split unitary induction -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open CoTempered Finsupp
open scoped Classical

universe w v u

/-- The branch starting at `x` over a reduced `r`, after `l` further inductions.
The coefficient of the ordinary Jacquet power includes the factorial. -/
structure SplitUnitaryBranch {W U : Type*} (S : DerivativeSystem W) (j : S.Rep ↪ U)
    (F A : Module.End ℕ (U →₀ ℕ)) (b : W) (r x : S.Rep) (l : ℕ) (σ : S.Rep) : Prop where
  induced : (A ^ l) (single (j x) 1) = single (j σ) 1
  param : S.param σ = S.param r + Multiset.replicate (2 * (l+1)) (b,1)
  order : (S.param σ).count (b,1) / 2 = l+1
  restrict : ∀ c d, (c,d) ∈ S.param r → S.gen σ c d = S.gen r c d
  branch : ∀ c d, (c,d) ∈ S.param x → S.gen σ c d = S.gen x c d
  highest : (F ^ (l+1)) (single (j σ) 1) = single (j r) ((l+1).factorial * 2^l)
  vanishes : (F ^ (l+2)) (single (j σ) 1) = 0

/-- Conditional split case of the unitary derivative calculation. Both first
summands must occur with the indicated Jacquet lower bound. -/
def SplitUnitaryStatement : Prop :=
  ∀ {W : Type w} {U : Type u} (S : DerivativeSystem.{w,v} W) (j : S.Rep ↪ U)
    (F A : Module.End ℕ (U →₀ ℕ)) (b : W),
    UnitaryLine S j F A (Multiset.replicate 2 (b,1)) 2 →
    (∀ t, PairRestriction S j t A (Multiset.replicate 2 (b,1))) →
    ∀ r x y, ¬Multiset.replicate 2 (b,1) ≤ S.param r → x ≠ y →
      A (single (j r) 1) = single (j x) 1 + single (j y) 1 →
      single (j r) 1 ≤ F (single (j x) 1) → single (j r) 1 ≤ F (single (j y) 1) →
      ∀ l : ℕ, ∃ σ τ, σ ≠ τ ∧
        (A ^ (l+1)) (single (j r) 1) = single (j σ) 1 + single (j τ) 1 ∧
        SplitUnitaryBranch S j F A b r x l σ ∧ SplitUnitaryBranch S j F A b r y l τ ∧
        (F ^ (l+1)) ((A ^ (l+1)) (single (j r) 1)) =
          single (j r) ((l+1).factorial * 2^(l+1))

end Langlands.Endoscopy.ECR
