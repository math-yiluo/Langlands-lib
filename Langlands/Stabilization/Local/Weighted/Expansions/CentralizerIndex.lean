import Langlands.Stabilization.Local.Weighted.EndoscopicIndex

/-! # The center diagram in the centralizer reduction of endoscopic coefficients -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z

/-- The two paths from the twisted Levi quotient of dual centers to the
adjoint Levi center in the barred datum, after the vertical identifications. -/
structure CentralizerSquare where
  top : Type u
  primed : Type u
  centralizer : Type u
  barred : Type u
  bottom : Type u
  [gt : CommGroup top]
  [gp : CommGroup primed]
  [gc : CommGroup centralizer]
  [gb : CommGroup barred]
  [gf : CommGroup bottom]
  datum : top →* primed
  descend : primed →* centralizer
  compare : centralizer →* bottom
  project : top →* barred
  lower : barred →* bottom
  ontoDatum : Function.Surjective datum
  ontoDescend : Function.Surjective descend
  ontoProject : Function.Surjective project
  square : (compare.comp descend).comp datum = lower.comp project
  finiteDatum : Finite datum.ker
  finiteDescend : Finite descend.ker
  finiteCompare : Finite compare.ker
  finiteProject : Finite project.ker
  finiteLower : Finite lower.ker

attribute [instance] CentralizerSquare.gt CentralizerSquare.gp CentralizerSquare.gc
  CentralizerSquare.gb CentralizerSquare.gf

namespace CentralizerSquare

variable (D : CentralizerSquare)

/-- The factors $i$, $e$ and $c$ of III.7.1(11) in kernel coordinates. -/
def i : ℂ := (Nat.card D.datum.ker : ℂ)⁻¹

def e : ℂ := (Nat.card D.descend.ker : ℂ)⁻¹

def c : ℂ := Nat.card D.compare.ker

/-- Weight on the barred datum. -/
def lowerWeight : ℂ := (Nat.card D.lower.ker : ℂ)⁻¹

end CentralizerSquare

/-- MW III.7.1(14), with the fibre of the restricted parameter projection
identified with the kernel of the right diagonal arrow. -/
def CentralizerIndexStatement : Prop :=
  (∀ D : CentralizerSquare.{u},
    D.i * D.e * D.c⁻¹ = (Nat.card D.project.ker : ℂ)⁻¹ * D.lowerWeight) ∧
  ∀ (S : Type v) [Fintype S] (B : Type w) [Fintype B] (p : S → B),
    Function.Surjective p → ∀ (D : S → CentralizerSquare.{u}) (b : B → ℂ),
    (∀ s, Nonempty ({t // p t = p s} ≃ (D s).project.ker)) →
    (∀ s, (D s).lowerWeight = b (p s)) →
    (∀ j, ∑ s ∈ Finset.univ.filter (fun s => p s = j),
      (D s).i * (D s).e * (D s).c⁻¹ = b j) ∧
    ∀ (V : Type z) [AddCommGroup V] [Module ℂ V] (σ : B → V),
      ∑ s, ((D s).i * (D s).e * (D s).c⁻¹) • σ (p s) = ∑ j, b j • σ j

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CentralizerIndexStatement
