import Langlands.Endoscopy.CoTempered.ArthurSection

/-! # Comparing regular values on two Weyl quotients -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining MeasureTheory

universe g g' r r'

namespace ArthurSection

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {w : Lift D D}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] [LocallyCompactSpace G']
    [NonarchimedeanGroup G'] {D' : Parabolic G'} {w' : Lift D' D'}

/-- Compatibility of the two measures in Weyl coordinates and of the normalized
multipliers on a common region. An entire change of multiplier equal to one at
zero accommodates shifts of the line normalization. -/
structure MatchesWeyl (C : ArthurSection D w.pullback) (C' : ArthurSection D' w'.pullback)
    (ι : w'.domain → w.domain) (c c' : ℂ) : Prop where
  measure : letI := C.measurable
            letI := C'.measurable
            MeasurePreserving (w.transports_pullback.quotient.symm ∘ ι ∘
              w'.transports_pullback.quotient) C'.μ C.μ
  overlap : (C.region ∩ C'.region).Nonempty
  factor : ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b Set.univ ∧ b 0 = 1 ∧
    ∀ z ∈ C.region ∩ C'.region, c * C.factor z = b z * (c' * C'.factor z)

end ArthurSection

/-- A finite expansion of the input on matching Weyl representatives, with a
constant shift of height, gives the same expansion of normalized values at zero. -/
def ArthurComparisonStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} {w : Lift D D} {π : Representation ℂ D.M V}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] [LocallyCompactSpace G']
    [NonarchimedeanGroup G'] {V' : Type r'} [AddCommGroup V'] [Module ℂ V']
    {D' : Parabolic G'} {w' : Lift D' D'} {π' : Representation ℂ D'.M V'}
    {C : ArthurSection D w.pullback} {C' : ArthurSection D' w'.pullback}
    {ι : w'.domain → w.domain} {c c' : ℂ}
    {F : SameLeviFamily D.M π} {F' : SameLeviFamily D'.M π'},
    IsClosed (D.M : Set G) → IsSmooth π → C.Regular π F → C'.Regular π' F' →
    C.MatchesWeyl C' ι c c' →
    ∀ {n : ℕ} (τ : Fin n → V' →ₗ[ℂ] V) (f : D.sections π) (f' : Fin n → D'.sections π')
      (x : G) (x' : G') (a : ℝ),
    (∀ (ℓ : SmoothDual π) i, ∃ ℓ' : SmoothDual π', ∀ v, ℓ'.val v = ℓ.val (τ i v)) →
    (∀ v' : D'.N, ∃ v : D.N, ι (Quotient.mk _ v') = Quotient.mk _ v ∧
      C.height (w.rep⁻¹ * v * x) = C'.height (w'.rep⁻¹ * v' * x') + a ∧
      D.eval π f (w.rep⁻¹ * v * x) = ∑ i, τ i (D'.eval π' (f' i) (w'.rep⁻¹ * v' * x'))) →
    D.eval (w.act π) (w.normalizedOperator π F c f) x =
      ∑ i, τ i (D'.eval (w'.act π') (w'.normalizedOperator π' F' c' (f' i)) x')

end Langlands.Endoscopy.CoTempered
