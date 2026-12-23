import Langlands.Stabilization.Local.WeightedCharacters.TraceTransfer

/-! # From geometric stabilization to invariant weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Classical Finset

universe u v w k r i a b c d

/-- The two expansions of a compact weighted character on one Levi interval,
with the geometric hypotheses of the compact theta comparison separated out. -/
structure SpectralComparison (W : Type k) [Group W] [TopologicalSpace W] where
  H : LocalComparison.{u,v,w,k,r,i} W
  G : H.Geometry
  comparison : G.ThetaComparison
  J : ∀ g, (H.B g).Test →ₗ[ℂ] ℂ
  recursion : H.D.ordinary.Recursion J (H.D.invariant J)
  expands : ∀ s, H.C.Expands H.f s
  stable : ∀ l t, LinearMap.ker (H.R.ordinary.proj (H.C.mid l t)) ≤
    LinearMap.ker (H.R.SI (H.C.mid l t))

variable {W : Type k} [Group W] [TopologicalSpace W]
    (S : SpectralComparison.{u,v,w,k,r,i} W)

namespace SpectralComparison

def ordinary (l : S.H.Λ) := S.H.D.invariant S.J l (S.H.x l)

def endoscopic (l : S.H.Λ) := S.H.C.invariantE l (S.H.x l)

def compact := S.H.D.compactInvariant (fun g => (S.J g).comp (S.H.D.incl g)) ⊤ S.H.f

/-- Common inducing data in the two compact descent formulas. The height fibre
may carry counting measure. A singleton fibre also covers a trace with no descent. -/
structure Reduction where
  I : Type b
  [finite : Fintype I]
  weight : I → ℂ
  Y : I → Type c
  [measurable : ∀ l, MeasurableSpace (Y l)]
  μ : ∀ l, Measure (Y l)
  Q : ∀ l, Y l → TraceContour.{u,v,w,k,r,i,a} W
  original : S.compact = ∑ l, weight l * ∫ y, (Q l y).ordinary ∂μ l
  transferred : S.H.C.compactE S.H.f = ∑ l, weight l * ∫ y, (Q l y).endoscopic ∂μ l

attribute [instance] Reduction.finite Reduction.measurable

variable {S} (R : Reduction.{u,v,w,k,r,i,a,b,c} S)

def Reduction.Stabilized : Prop := ∀ l y, (R.Q l y).G.Stabilized

end SpectralComparison

/-- An induction family closed under the proper Levi terms on the compact
comparison tests. The two identifications are separate changes of ambient group. -/
structure LeviComparisons (W : Type k) [Group W] [TopologicalSpace W] where
  I : Type d
  rank : I → ℕ
  term : I → SpectralComparison.{u,v,w,k,r,i} W
  reduction : ∀ j, SpectralComparison.Reduction.{u,v,w,k,r,i,a,b,c} (term j)
  lower : ∀ j (l : (term j).H.Λ), l ≠ ⊤ → ∃ n, rank n < rank j ∧
    (term j).endoscopic l = (term n).endoscopic ⊤ ∧
    (term j).ordinary l = (term n).ordinary ⊤

variable (F : LeviComparisons.{u,v,w,k,r,i,a,b,c,d} W)

def LeviComparisons.Stabilized : Prop :=
  ∀ j, (F.term j).G.Stabilized ∧ (F.reduction j).Stabilized

/-- Mœglin–Waldspurger X.4.5(i), pp. 1195–1196. Compact expansions, the
induction step, and stabilization on the original compact test. -/
def GeometricStabilizationStatement : Prop :=
  ∀ {W : Type k} [Group W] [TopologicalSpace W],
    (∀ S : SpectralComparison.{u,v,w,k,r,i} W, S.G.Stabilized →
      S.H.C.compactE S.H.f = ∑ l, S.endoscopic l ∧
      S.compact = ∑ l, S.ordinary l ∧
      ((∀ l, l ≠ ⊤ → S.endoscopic l = S.ordinary l) →
        (S.H.C.compactE S.H.f = S.compact ↔ S.endoscopic ⊤ = S.ordinary ⊤)) ∧
      ∀ R : SpectralComparison.Reduction.{u,v,w,k,r,i,a,b,c} S,
        R.Stabilized → S.H.C.compactE S.H.f = S.compact) ∧
    ∀ F : LeviComparisons.{u,v,w,k,r,i,a,b,c,d} W, F.Stabilized → ∀ j,
      let S := F.term j
      S.endoscopic ⊤ = S.ordinary ⊤ ∧
      ∀ f, (S.H.A ⊤).classOf f = S.H.f →
        S.H.C.invariantE ⊤ ((S.H.B ⊤).classOf (S.H.D.incl ⊤ f)) =
          S.H.D.invariant S.J ⊤ ((S.H.B ⊤).classOf (S.H.D.incl ⊤ f))

end Langlands.Stabilization.Local.WeightedCharacters
