import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.BushnellKutzko.TypeJacquetCompression

noncomputable section

namespace Langlands.Jacquet

open Langlands.GeneralLinear Langlands.Conductor

universe u v

/-- Every power of the compression by a strictly ordered diagonal element is nonzero
on the positive principal-level fixed vectors of a spherical irreducible smooth complex
representation of `GL_{m+1}(E)`. The diagonal entries have strictly increasing absolute
values, expressed using the multiplicative valuation of `E`. Sphericity is the existence
of a nonzero vector fixed at level zero.

The Jacquet comparison behind the statement is Casselman's Theorem 3.3.1 and Proposition
4.1.4 (1995 draft, pp. 35 and 38), with Borel's comparison at Iwahori level (1976, Lemma 4.7,
p. 248). -/
def SphericalCompressionNonNilpotentStatement : Prop :=
  ∀ {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {m : ℕ} (d : Fin (m + 1) → Eˣ),
    (∀ x z : Fin (m + 1), x < z →
      ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E)) →
    ∀ (a : ℕ), 0 < a →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GL (Fin (m + 1)) E) V) (hρ : IsSmooth ρ),
      ρ.IsIrreducible →
      (∃ x : V, x ≠ 0 ∧ x ∈ fixedVectors ρ (principalLevelOpenSubgroup E m 0).toSubgroup) →
      ∀ k : ℕ, ∃ x ∈ fixedVectors ρ (principalLevelOpenSubgroup E m a).toSubgroup,
        (compressionMap ρ hρ (principalLevelOpenSubgroup E m a)
          (isCompact_principalLevelOpenSubgroup E m a) (Iwasawa.diagonalUnits d) ^ k) x ≠ 0

end Langlands.Jacquet
