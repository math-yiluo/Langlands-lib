import Langlands.Ngo.Counting.ExtensionMass
import Langlands.Ngo.Counting.FiniteQuotientComparison

/-! # Comparison of rational quotient counts over finite extensions -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u v

/-- Ngô 8.1.14 for rational fppf quotient objects. Equality over all
sufficiently large finite extensions implies equality over every finite
extension, including the base field. -/
def ExtensionComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k]
    (G G' : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
    [LocallyOfFiniteType G'.X.hom] [Group.FG (componentGroup k G')]
    (X X' : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType X'.hom]
    (a : SchemeAction G.toGrp X) (a' : SchemeAction G'.toGrp X'),
    HasQuasiCompactGeometricStabilizers k G a → HasFiniteTypeLatticeQuotients k G a →
    HasQuasiCompactGeometricStabilizers k G' a' → HasFiniteTypeLatticeQuotients k G' a' →
    ∀ (K : Type v) [Field K] [CharZero K]
      (χ : geometricPoints k G →* Kˣ) (χ' : geometricPoints k G' →* Kˣ),
      (∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p) →
      (∀ p, χ' (geometricFrobeniusOnPoints k G'.toGrp p) = χ' p) →
      IsOfFinOrder χ → IsOfFinOrder χ' →
      (∀ (E : Type u) [Field E] [Algebra k E] [Finite E],
        (∃! m, IsExtensionMass k G a χ E m) ∧ (∃! m, IsExtensionMass k G' a' χ' E m)) ∧
      ∀ N : ℕ, (∀ (E : Type u) [Field E] [Algebra k E] [Finite E], N ≤ Module.finrank k E →
        ∃ m, IsExtensionMass k G a χ E m ∧ IsExtensionMass k G' a' χ' E m) →
        ∀ (E : Type u) [Field E] [Algebra k E] [Finite E],
          ∃! m, IsExtensionMass k G a χ E m ∧ IsExtensionMass k G' a' χ' E m

end Langlands.Ngo.Counting
