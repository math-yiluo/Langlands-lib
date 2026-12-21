import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.BaseChange.TwistedCharacter.Basic

noncomputable section

namespace Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart

open MeasureTheory HarmonicAnalysis BaseChange

universe u v w z

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {θ : MulAut G} {τ : MulAut M}
  (P : ParabolicChart (TwistedSpace.ofAut θ) (TwistedSpace.ofAut τ))
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {W : Type z} [AddCommGroup W] [Module ℂ W]

/-- Evaluation in the full space of smooth normalized induced sections, with right
translation and the operator induced by `A` using pullback along the inverse twist. -/
structure InducedModel (σ : Representation ℂ M V) (π : Representation ℂ G W)
    (A : Module.End ℂ V) (T : Module.End ℂ W) where
  ev : G → W →ₗ[ℂ] V
  injective : Function.Injective (fun w => fun g => ev g w)
  translate : ∀ g h w, ev g (π h w) = ev (g * h) w
  twist : ∀ g w, ev (θ g) (T w) = A (ev g w)
  covariance : ∀ (m : M) (u : P.U) g w,
    ev (P.i m * u.val * g) w = (P.root m : ℂ) • σ m (ev g w)
  full : ∀ (F : G → V),
    (∀ (m : M) (u : P.U) g, F (P.i m * u.val * g) = (P.root m : ℂ) • σ m (F g)) →
    ∀ J : OpenSubgroup G, (∀ (j : J) g, F (g * j.val) = F g) →
      ∃ w, ∀ g, ev g w = F g

/-- The twisted induction trace formula for an involution and a parabolic chart
with the indicated Iwasawa measures. The identity twist gives the ordinary formula. -/
def InductionTraceStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [TotallyDisconnectedSpace M] [SecondCountableTopology M]
    {θ : MulAut G} {τ : MulAut M}
    (P : ParabolicChart (TwistedSpace.ofAut θ) (TwistedSpace.ofAut τ))
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure],
    Function.Involutive θ → (∀ m, P.j m = P.i m) → P.Iwasawa dg dm →
    (∀ m n, (P.root (m * n) : ℂ) = (P.root m : ℂ) * P.root n) →
    ∀ {V : Type w} [AddCommGroup V] [Module ℂ V]
      {W : Type z} [AddCommGroup W] [Module ℂ W]
      (σ : Representation ℂ M V) (π : Representation ℂ G W)
      (hσ : IsAdmissible σ) (hπ : IsAdmissible π)
      (A : Module.End ℂ V) (T : Module.End ℂ W),
      P.InducedModel σ π A T →
      ∀ (f : SchwartzBruhat G) (φ : SchwartzBruhat M),
        (∀ m, φ m = P.constant 1 f m) →
        twistedDistribution dg π hπ T f = twistedDistribution dm σ hσ A φ

end Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart
