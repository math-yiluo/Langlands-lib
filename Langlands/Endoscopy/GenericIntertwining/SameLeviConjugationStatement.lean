import Langlands.Endoscopy.GenericIntertwining.SameLevi

/-! # Conjugation of same-Levi integrals by a Weyl lift

`L(x̃) ∘ J_{R|Q}(π) = J_{x̃Rx̃⁻¹|x̃Qx̃⁻¹}(xπ) ∘ L(x̃)` on the domain of absolute
convergence, for measures matched by conjugation (AGIKMS §A.6, the second
equality of the proof of Proposition 1.7.2, before normalization).
-/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `x : Lift D E`, let `Q, R` be parabolic decompositions with Levi `D.M`
and `Q', R'` ones with Levi `E.M` such that `x̃` conjugates `Q` onto `Q'` and
`R` onto `R'`. Let `ν`, `ν'` be measures on `(N_Q ∩ N_R) \ N_R` and
`(N_{Q'} ∩ N_{R'}) \ N_{R'}` such that the map `φ` induced by `v ↦ x̃ v x̃⁻¹`
carries `ν` to `ν'`. If `J : I_Q(π) → I_R(π)` and `J' : I_{Q'}(xπ) → I_{R'}(xπ)`
are given by their same-Levi integrals for `ν` and `ν'` on all sections and at
every point, then `L(x̃) ∘ J = J' ∘ L(x̃)`. The Levi `D.M` is closed and `π` is
smooth. -/
def SameLeviConjugationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E : Parabolic G} (x : Lift D E) (Q R : LeviParabolic D.M) (Q' R' : LeviParabolic E.M)
    (h : x.Transports Q Q') (h' : x.Transports R R') (π : Representation ℂ D.M V),
    IsClosed (D.M : Set G) → IsSmooth π →
    ∀ [MeasurableSpace (WeylQuotient Q.N R.N 1)] [MeasurableSpace (WeylQuotient Q'.N R'.N 1)]
      (ν : Measure (WeylQuotient Q.N R.N 1)) (ν' : Measure (WeylQuotient Q'.N R'.N 1))
      (φ : WeylQuotient Q.N R.N 1 → WeylQuotient Q'.N R'.N 1),
      (∀ v : R.N, φ (Quotient.mk _ v) =
        Quotient.mk _ (⟨x.rep * v * x.rep⁻¹, (h'.radical v).mp v.property⟩ : R'.N)) →
      MeasurePreserving φ ν ν' →
    ∀ (J : (Q.toParabolic.ind π).IntertwiningMap (R.toParabolic.ind π))
      (J' : (Q'.toParabolic.ind (x.act π)).IntertwiningMap (R'.toParabolic.ind (x.act π))),
      Q.Realizes R π ν J → Q'.Realizes R' (x.act π) ν' J' →
      (h'.left π 1).comp J = J'.comp (h.left π 1)

end Langlands.Endoscopy.GenericIntertwining
