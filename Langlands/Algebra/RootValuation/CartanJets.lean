import Langlands.Algebra.RootValuation.TwistedBasis
import Langlands.AlgebraicGeometry.JetLoci

/-! # The finite jet locus of a twisted Cartan stratum -/

noncomputable section

open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat

namespace Langlands.RootValuation

open Module AffineJet

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {w : V ≃ₗ[k] V} {ζ : k} {ℓ n : ℕ}

namespace TwistedBasis

/-- The coefficient of degree `j` in the tame parameter after applying `a` to
the expansion of a jet. Coefficients above the truncation are set to zero. -/
def jetForm (E : TwistedBasis w ζ ℓ n) (N : ℕ) (a : V →ₗ[k] k) (j : ℕ) :
    (Fin n × Fin N → k) →ₗ[k] k :=
  if h : j / ℓ < N then
    ∑ i, if (E.shift i).val = j % ℓ then
      a (E.basis i) • (LinearMap.proj (i, ⟨j / ℓ, h⟩) : (Fin n × Fin N → k) →ₗ[k] k)
      else 0
  else 0

/-- The equations imposing the lower bounds on all root orders. -/
def equations (E : TwistedBasis w ζ ℓ n) (N : ℕ) (α : I → V →ₗ[k] k) (m : I → ℕ) :
    (Σ i, Fin (m i)) → (Fin n × Fin N → k) →ₗ[k] k :=
  fun ij => E.jetForm N (α ij.1) ij.2.val

/-- The exact-order stratum in base power series coordinates. -/
def sourceArcs (E : TwistedBasis w ζ ℓ n) (α : I → V →ₗ[k] k) (m : I → ℕ) :
    Set (Fin n → PowerSeries k) :=
  E.expand ⁻¹' cartanStratum α w ζ m

/-- The corresponding jet locus, imposing nonvanishing in each first allowed degree. -/
def sourceLocus (E : TwistedBasis w ζ ℓ n) (N : ℕ) (α : I → V →ₗ[k] k) (m : I → ℕ) :
    Set (space k (Fin n) N) :=
  linearCut (E.equations N α m) (fun i => E.jetForm N (α i) (m i))

end TwistedBasis

/-- The root coefficient formula and rank of the family of vanishing conditions. -/
def CartanRankStatement : Prop :=
  ∀ (k V I : Type*) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (w : V ≃ₗ[k] V) (ζ : k) (ℓ n : ℕ) (E : TwistedBasis w ζ ℓ n) (N : ℕ),
    (∀ (x : Fin n → PowerSeries k) (a : V →ₗ[k] k) (j : ℕ), j < ℓ * N →
      E.jetForm N a j (truncate N x) = a (E.expand x j)) ∧
    ∀ (α : I → V →ₗ[k] k) (m : I → ℕ), (∀ i, m i < ℓ * N) →
      finrank k (⨅ ij, LinearMap.ker (E.equations N α m ij) :
        Submodule k (Fin n × Fin N → k)) + linearCost α w ζ m (ℓ * N) = n * N

/-- The exact Cartan stratum is cut out at level `N` with the coefficient codimension. -/
def CartanJetsStatement : Prop :=
  ∀ (k V I : Type*) [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Finite I] (w : V ≃ₗ[k] V) (ζ : k) (ℓ n : ℕ)
    (E : TwistedBasis w ζ ℓ n) (N : ℕ) (α : I → V →ₗ[k] k) (m : I → ℕ),
    0 < N → (∀ i, m i < ℓ * N) →
    Realizes (E.sourceArcs α m) (E.sourceLocus N α m) ∧
    ((cartanStratum α w ζ m).Nonempty →
      IsIrreducible (E.sourceLocus N α m) ∧
      schemeCodim (E.sourceLocus N α m) = (linearCost α w ζ m (ℓ * N) : ℕ∞) ∧
      arcCodim (E.sourceArcs α m) = (linearCost α w ζ m (ℓ * N) : ℕ∞))

end Langlands.RootValuation
