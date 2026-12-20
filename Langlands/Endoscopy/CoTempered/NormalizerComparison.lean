import Langlands.Endoscopy.CoTempered.MaximalReflection
import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # Comparison of the normalized reflection with the normalized operator of the Tits lift

For the maximal reflection of `Langlands.Endoscopy.CoTempered.MaximalReflection`,
`R(s) = r(s)⁻¹ J(s)` with the Weyl integral `J(s)` of the Tits lift `w̃`, and a same-Levi
family `F_s` with `F_s(D, w̃⁻¹Dw̃) = r_A(s)⁻¹ J_{w̃⁻¹Dw̃|D}(π_s)` on the region of
convergence, the identity `e(s) R(s) = κ(s) L(w̃) ∘ F_s(D, w̃⁻¹Dw̃)` on a punctured
neighbourhood of `0`, from the scalar identity `e r⁻¹ = κ r_A⁻¹` on the region of
convergence, meromorphy on a connected set, and regularity on a punctured neighbourhood
of `0`. See the paired Markdown.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.NormalizerComparison
open Filter _root_.Topology MeasureTheory
open Langlands.Endoscopy.GenericIntertwining
open Langlands.Endoscopy.CoTempered.MaximalReflection

universe u v

/-- Let `w̃ = titsLift D ls ε hw` and `Q = w̃⁻¹Dw̃` (`w̃.pullback`). Let `R(s)` be normalized
(`Normalized K w̃ π μ r R S A`): `R(s) = r(s)⁻¹ J(s)` on the region `A` with `J(s)` the Weyl
integral for `μ`, and meromorphic coefficients on the connected open set `S ⊇ A ∪ {0}`.
Let `F_s` be same-Levi families with `F_s(D, Q) = r_A(s)⁻¹ J'(s)` on `A`, where `J'(s)` is
the same-Levi integral for a measure `ν` that conjugation by `w̃` carries to `μ`. Assume
`e(s) r(s)⁻¹ = κ(s) r_A(s)⁻¹` on `A`, `e` analytic on `S`, the coefficients of
`N(s) = κ(s) L(w̃) ∘ F_s(D, Q)` meromorphic on `S`, every section lying on a flat family,
and the coefficients of `R` and `N` analytic at every point of a punctured neighbourhood
of `0`. Then `e(s) R(s) = N(s)` on a punctured neighbourhood of `0`. -/
def NormalizerComparisonStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (K : Subgroup G) (ls ε : G)
    (hw : ∀ g : G, g ∈ D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ D.M)
    (π : ℂ → Representation ℂ D.M V)
    [MeasurableSpace (titsLift D ls ε hw).domain]
    [MeasurableSpace (WeylQuotient D.N (titsLift D ls ε hw).pullback.N 1)]
    (μ : Measure (titsLift D ls ε hw).domain)
    (ν : Measure (WeylQuotient D.N (titsLift D ls ε hw).pullback.N 1))
    (r rA e κ : ℂ → ℂ) (S A : Set ℂ)
    (R : ∀ s, (D.ind (π s)).IntertwiningMap (D.ind ((titsLift D ls ε hw).act (π s))))
    (F : ∀ s, SameLeviFamily D.M (π s)),
    IsClosed (D.M : Set G) → (∀ s, IsSmooth (π s)) →
    MeasurePreserving (titsLift D ls ε hw).transports_pullback.quotient ν μ →
    Normalized K (titsLift D ls ε hw) π μ r R S A →
    (∀ s ∈ A, ∃ J' : (D.ind (π s)).IntertwiningMap
        ((titsLift D ls ε hw).pullback.toParabolic.ind (π s)),
      D.toLevi.Realizes (titsLift D ls ε hw).pullback (π s) ν J' ∧
        ∀ f, F s D.toLevi (titsLift D ls ε hw).pullback f = (rA s)⁻¹ • J' f) →
    (∀ s ∈ A, e s * (r s)⁻¹ = κ s * (rA s)⁻¹) →
    AnalyticOnNhd ℂ e S →
    (∀ f, Flat D K π f → ∀ g ω,
      MeromorphicOn
        (coeff (fun s => (titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ s)) f g ω) S) →
    (∀ (z : ℂ) (f₁ : D.sections (π z)), ∃ f, Flat D K π f ∧ f z = f₁) →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ f, Flat D K π f → ∀ g ω,
      AnalyticAt ℂ (coeff R f g ω) s ∧
        AnalyticAt ℂ
          (coeff (fun s => (titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ s)) f g ω) s) →
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π s),
      e s • R s f = (titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ s) f

end Langlands.Endoscopy.CoTempered.NormalizerComparison
