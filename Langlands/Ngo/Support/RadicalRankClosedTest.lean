import Langlands.Ngo.Support.LisseSpecialization
import Langlands.Ngo.Nonstandard.RadicalCoordinates

/-! # Rank of a geometric pairing on a locally closed set -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry Langlands.Ngo.Nonstandard

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- A presentation of the quotient by the radical of the geometric form at `x`
with the indicated dimension. -/
def HasRadicalQuotientRank {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}
    {T : Modules ℓ X} (ω : CondensedQbarPairing ℓ X T) (x : X) (n : ℕ) : Prop :=
  ∃ (V : Type (u+1)) (_ : AddCommGroup V) (_ : Module (PadicAlgCl ℓ) V)
    (q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V),
    IsRadicalProjection ω x q ∧ Module.Finite (PadicAlgCl ℓ) V ∧ Module.finrank (PadicAlgCl ℓ) V = n

/-- A closed point calculation of the quotient dimension on a stratum controls
all radical projections on it, including those chosen for the cap operators. -/
def RadicalRankClosedTestStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [PerfectField K]
    (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] [QuasiCompact p] (H : Db ℓ X) (m : ℤ)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X m).obj H)),
    IsAlternatingCoefficientPairing ℓ X _ ω →
    ∀ (Z : Set X) (n : ℕ), IsLocallyClosed Z →
      (∀ t ∈ Z, IsClosed ({t} : Set X) → HasRadicalQuotientRank ω t n) →
      ∀ s ∈ Z, ∀ (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
        (q : (fiber ℓ X s).obj ((ordinary ℓ X m).obj H) →ₗ[PadicAlgCl ℓ] V),
        IsRadicalProjection ω s q → Module.Finite (PadicAlgCl ℓ) V ∧ Module.finrank (PadicAlgCl ℓ) V = n

end Langlands.Ngo.Support
