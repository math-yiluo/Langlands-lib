import Langlands.Representation.Classification.MoeglinWaldspurgerDerivativeData

/-! # Left cuspidal derivatives of the doubled translates in AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger Langlands.MoeglinWaldspurger.Derivation
open Langlands.Aubert.SegmentPolynomialSurjectivity
universe u v
namespace MixedPoints

/-- The negative translates added on the distinguished cuspidal line,
starting at coordinate `c` and retaining both copies. -/
def doubled (c : ℤ) : ℕ → Multisegment
  | 0 => 0
  | k+1 => {point c, point c} + doubled (c+1) k

/-- Highest left derivative with specified multiplicity, for any choices of
the two Langlands head classes on the same cuspidal line. -/
def Highest {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) (a : Multisegment) (c : ℤ)
    (k : ℕ) (b : Multisegment) : Prop :=
  ∀ {n m : ℕ} (π : Label.{u,v} F T n) (σ : Label.{u,v} F T m),
    HeadClass F T ρ x a n π → HeadClass F T ρ x b m σ → LDrel F T ρ x c π k σ
end MixedPoints
open MixedPoints

/-- Added translates leave every earlier highest derivative unchanged on the
old part. In a range with no old unmatched endings at or below its last
coordinate, the derivatives strip the added points two at a time. -/
def MixedPointsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) (a : Multisegment) (c : ℤ) (r : ℕ),
    (∀ y : ℤ, y < c → Highest.{u,v} F T ρ x (a + doubled c r) y
      (unmatched a y).card (leftDerivative a y + doubled c r)) ∧
    ∀ l ≤ r, (∀ y : ℤ, y < c + (l : ℤ) → unmatched a y = 0) →
      (∀ I ∈ a, c + (l : ℤ) ≤ I.ending) ∧
      ∀ j : ℕ, j < l → Highest.{u,v} F T ρ x (a + doubled (c+j) (r-j)) (c+j) 2
        (a + doubled (c+j+1) (r-j-1))

end Langlands.Endoscopy.CoTempered
