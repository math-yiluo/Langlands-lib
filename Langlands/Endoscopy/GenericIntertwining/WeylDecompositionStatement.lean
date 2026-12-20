import Langlands.Endoscopy.GenericIntertwining.SameLevi

/-! # The Weyl integral as a left translation of a same-Levi integral

`J_P(w, π) = L(w̃) ∘ J_{w⁻¹P'|P}(π)` on the domain of absolute convergence,
for the measure on `(N_P ∩ N_{w⁻¹P'}) \ N_{w⁻¹P'}` transported from the one on
`(w̃ N_P w̃⁻¹ ∩ N_{P'}) \ N_{P'}` by conjugation (Arthur §2.3, AGIKMS §A.6).
-/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `x : Lift D E` and let `Q` (Levi `D.M`) be `x̃⁻¹ E x̃`. If `J` is the Weyl
integral of `x` for the measure `μ` and `J'` is the same-Levi integral from `D`
to `Q` for a measure `ν` that conjugation by `x̃` carries to `μ`, both given by
their integral formulas on all sections and at every point, then
`J = L(x̃) ∘ J'`. The Levi `D.M` is closed and `π` is smooth. -/
def WeylDecompositionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E : Parabolic G} (x : Lift D E) (Q : LeviParabolic D.M) (h : x.Transports Q E.toLevi)
    (π : Representation ℂ D.M V),
    IsClosed (D.M : Set G) → IsSmooth π →
    ∀ [MeasurableSpace x.domain] [MeasurableSpace (WeylQuotient D.N Q.N 1)]
      (μ : Measure x.domain) (ν : Measure (WeylQuotient D.N Q.N 1)),
      MeasurePreserving h.quotient ν μ →
    ∀ (J : (D.ind π).IntertwiningMap (E.ind (x.act π)))
      (J' : (D.ind π).IntertwiningMap (Q.toParabolic.ind π)),
      x.Realizes π μ J → D.toLevi.Realizes Q π ν J' →
      J = (h.left π 1).comp J'

end Langlands.Endoscopy.GenericIntertwining
