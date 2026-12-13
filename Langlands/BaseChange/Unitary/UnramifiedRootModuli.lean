import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility
import Langlands.BaseChange.Unitary.PrincipalSeriesIntertwiningCovariance

/-! # Haar moduli for a simple relative root -/

noncomputable section

open scoped NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

/-- The modulus identities for conjugation on simple root groups and on the full radical. -/
def UnramifiedRootModuli {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
    [NonarchimedeanGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (_ : RationalRootModel M R) : Prop :=
  (∀ n : B.WeylRepresentative,
    Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical n)) ∧
  ∃ h : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G),
    ∀ i ∈ R.simple, ∀ s : B.WeylRepresentative, s.classOf = R.reflection i →
      (B.borel.halfModulus (T.atUniformizer (R.coroot i)) : ℂ) =
        ((T.q : ℂ) ^ (R.kind i).weightedMultiplicity)⁻¹ ∧
      ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
        (((B.radicalModulus h s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m

end Langlands.BaseChange.Unitary.PrincipalSeries
