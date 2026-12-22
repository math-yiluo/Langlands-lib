import Langlands.Endoscopy.Tempered.PfaffianSumStatement

/-! # The paired alternating sum on skew blocks -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

universe u v w

/-- For blocks with upper entries `a j`, the multiplicity is the number
of orders of the blocks times the number of orientations. -/
def PfaffianBlocksStatement : Prop :=
  ∀ {F : Type u} [Field F] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {J : Type w} [Fintype J] (e : J × Bool ≃ ι) (A : Matrix ι ι F) (a : J → F),
    (∀ j k, j ≠ k → ∀ b c, A (e (j,b)) (e (k,c)) = 0) →
    (∀ j, A (e (j,false)) (e (j,true)) = a j) →
    (∀ j, A (e (j,true)) (e (j,false)) = -a j) →
    pfaffianSum e A = (Nat.factorial (Fintype.card J) : F) * 2 ^ Fintype.card J * ∏ j, a j

end Langlands.Endoscopy.Tempered
