import Langlands.Stabilization.TwistedElliptic.TotalZero
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The product and cohomology calculation in the comparison of transfer factors -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Filter Topology

universe u v

/-- The comparison for one parameter, after passing to adelic classes and
choosing finite sets supporting the nontrivial local factors. -/
def TransferComparisonStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
    (D E : CoeffComplex Γ) [Subsingleton D.A] [Subsingleton D.C] [Subsingleton E.A]
    (q : D.Map E) (y : D.cycles) (x : E.cycles) (t : E.B)
    (p : E.H0 →* ℂˣ) (s : D.H0 →* ℂˣ)
    (S R : Type v) [Fintype S] [DecidableEq S] [Fintype R]
    (W : R → Type v) [∀ r, Fintype (W r)]
    (below : ∀ r, W r → S) (χ : ∀ r, W r → ℂˣ)
    (T : Type v) [Fintype T] (ω : T → ℂˣ)
    (X : Type v) (l : Filter X) [l.NeBot] (II : S → X → ℂˣ)
    (imp impBar : X → ℂˣ) (norm : T → X → ℂˣ) (ratio : X → ℂˣ) (δ : ℂˣ),
    (∀ σ, x.val.2.1 σ = E.β σ t / t * q.b (y.val.2.1 σ)) →
    x.val.2.2 = E.g t →
    p.comp q.onH0 = s →
    (∀ r, ∏ w, χ r w = 1) →
    (∀ v, Tendsto (II v) l (𝓝 (∏ r, ∏ w with below r w = v, χ r w))) →
    Tendsto imp l (𝓝 (p (E.classOf x))⁻¹) →
    Tendsto impBar l (𝓝 (s (D.classOf y))⁻¹) →
    (∀ v, Tendsto (norm v) l (𝓝 (ω v))) →
    (∀ᶠ z in l, ratio z = (∏ v, II v z) * (imp z * (impBar z)⁻¹) * ∏ v, norm v z) →
    Tendsto ratio l (𝓝 δ) →
    E.classOf x = q.onH0 (D.classOf y) ∧
    p (E.classOf x) = s (D.classOf y) ∧
    Tendsto (fun z => ∏ v, II v z) l (𝓝 1) ∧ δ = ∏ v, ω v

end Langlands.Stabilization.Descent
