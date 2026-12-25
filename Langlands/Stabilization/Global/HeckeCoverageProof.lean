import Langlands.Stabilization.Global.HeckeCoverage

/-! # Proof of simultaneous transfer on the twisted Hecke space -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeNormalization
open Spectral.AdelicTwist.Stability

universe r u v w b k

/-- Every matching adelic representative of an ambient test yields an aligned
matching Hecke test, and for each ambient Hecke test one level carries a
simultaneous choice of matching data for all active endoscopic data. -/
theorem heckeCoverage : HeckeCoverageStatement.{r,u,v,w,b,k} := by
  intro hChart hLev hUnit hWh hProd hNorm hTr F _ _ X _ _ A _ _ _ _ _ κ H _ _ K ram SpecIndex
    T S Index D₀ D B P N d I ε hε hOC hTC hIn hCof
  -- Transfer at any matching level, through the rescaled rows.
  have hTrans : P.Transfers := by
    intro j f φ hφ V g m
    obtain ⟨a, hcont, L, hamb, hsrc⟩ := hOC j
    have hfin : HasFiniteProduct (a.epsilon ε) 1 := (hWh hProd a ε hε).1
    obtain ⟨h, -, -⟩ := (hNorm (a.epsilon ε) hfin).2.2 (B.source j).tests hcont
    obtain ⟨y, hal, hy⟩ := hsrc g
    refine ⟨y, ?_, hal⟩
    exact (hamb h f φ hφ).trans
      ((congrArg L (HeckeNormalization.class_of_match h m)).symm.trans hy.symm)
  -- One level for all active data.
  have hCov : P.Covers H N d I := by
    intro f
    obtain ⟨-, e, he, hev⟩ := hChart hLev hUnit X T K hTC
    have hev' : ∀ᶠ V in atTop,
        (X.V ⊆ V ∧ f.val ∈ X.Level V ∧ IsUnitOff K.L V (e f).val) ∧ ram ⊆ V :=
      (hev f).and (eventually_ge_atTop ram)
    obtain ⟨V, hAt, ⟨hXV, hmem, hunit⟩, hram⟩ :=
      ((hCof f (e f) (he f)).and_eventually hev').exists
    let a : X.Level V := ⟨f.val, hmem⟩
    have ha : includeLevel a = f := rfl
    have key : ∀ j, ∃ (g : (B.source j).twist.Test) (y : (D.X (P.site j)).D.space),
        j ∈ B.E V → (B.source j).tests.IsMatch V (e f) g ∧ (P.M j).Matches f y ∧
          HeckeDiagram.Aligned.{r,u,v,w,0} D (P.site j) y (sourceTest B j g) := by
      intro j
      have hT := hTr (B.source j).tests (B.source j).norms (B.source j).stable
        (hIn.each j).induction (e f)
      by_cases hj : j ∈ B.E V
      · have hr : B.r j ⊆ V := (B.level V hram j).mp hj
        have hbad : (B.source j).tests.bad ⊆ V :=
          (hIn.each j).bad.trans (Finset.union_subset hram hr)
        obtain ⟨g, hg⟩ := hT.2.1 V hbad hunit
        obtain ⟨y, hy, hal⟩ := hTrans j f (e f) (he f) V g hg
        exact ⟨g, y, fun _ => ⟨hg, hy, hal⟩⟩
      · obtain ⟨_, g, -⟩ := hT.1.exists
        exact ⟨g, 0, fun h => absurd h hj⟩
    choose g y hgy using key
    refine ⟨V, hXV, a, ha, e f, hAt a ha hunit, g, fun j hj => (hgy j hj).1, y,
      fun j hj => ?_, fun j hj => (hgy j hj).2.2⟩
    rw [ha]
    exact (hgy j hj).2.1
  exact ⟨hTrans, hCov⟩

end Langlands.Stabilization.Global
