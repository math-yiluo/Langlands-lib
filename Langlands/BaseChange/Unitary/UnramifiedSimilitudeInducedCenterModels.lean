import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Rational Borel models with induced centre for unramified similitude groups -/

noncomputable section

namespace Langlands.BaseChange.Unitary

/-- The Borel data of the base and upper unramified similitude groups and of their standard
Levis are each the Borel data of a rational Borel model with induced centre, over a
nonarchimedean local field in the universe of the group. -/
def UnramifiedSimilitudeInducedCenterModels
    {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n) :
    Prop :=
  (∃ (k : Type _) (_ : Field k) (_ : TopologicalSpace k) (_ : ValuativeRel k)
      (_ : IsNonarchimedeanLocalField k)
      (M : PrincipalSeries.RationalBorelModel k D.base.principalSeriesBorel),
      M.HasInducedCenter) ∧
  (∃ (k : Type _) (_ : Field k) (_ : TopologicalSpace k) (_ : ValuativeRel k)
      (_ : IsNonarchimedeanLocalField k)
      (M : PrincipalSeries.RationalBorelModel k D.upper.principalSeriesBorel),
      M.HasInducedCenter) ∧
  (∀ P, ∃ (k : Type _) (_ : Field k) (_ : TopologicalSpace k) (_ : ValuativeRel k)
      (_ : IsNonarchimedeanLocalField k)
      (M : PrincipalSeries.RationalBorelModel k (D.base.standardLeviPrincipalSeriesBorel P)),
      M.HasInducedCenter) ∧
  (∀ P, ∃ (k : Type _) (_ : Field k) (_ : TopologicalSpace k) (_ : ValuativeRel k)
      (_ : IsNonarchimedeanLocalField k)
      (M : PrincipalSeries.RationalBorelModel k (D.upper.standardLeviPrincipalSeriesBorel P)),
      M.HasInducedCenter)

end Langlands.BaseChange.Unitary
