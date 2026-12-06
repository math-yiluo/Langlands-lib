import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalFourierDescent
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityProof

/-!
# Fourier regularity of regular subgroup orbital distributions

Compact-support Howe finiteness for large subgroups implies that their regular orbital
Fourier transforms have locally integrable densities. The proof uses the elliptic case
and dimension induction through proper idempotent centralizers.
-/

namespace Langlands.HarmonicAnalysis

open MeasureTheory UnitConjugation QuotientIntegration Module

universe u v

/-- Howe finiteness on the conjugacy saturation of compact sets, with invariance
under an open finite-index subgroup of units containing the commutators. -/
def SubgroupCompactHoweFinitenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
      ∀ (ω : Set A), IsCompact ω → ∀ (L : AddSubgroup A), IsOpen (L : Set A) →
        FiniteDimensional ℂ ((subgroupInvariantSupportedIn Γ ω).map (restrictToLatticeTests L))

/-- Compact-support Howe finiteness for large subgroups implies Fourier local
integrability of every regular subgroup orbital distribution. -/
def SubgroupOrbitalFourierRegularityFromHoweStatement : Prop :=
  SubgroupCompactHoweFinitenessStatement.{u, v} →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
      ∀ X ∈ regularSet F A, SubgroupOrbitalFourierRegularityAt F A X

/-- The elliptic case closes the induction on the dimension of the algebra. -/
private theorem subgroupOrbitalFourierRegularityAt_of_finrank_eq
    (hHowe : SubgroupCompactHoweFinitenessStatement.{u, v})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) :
    ∀ (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
      finrank F A = n → ∀ X ∈ regularSet F A, SubgroupOrbitalFourierRegularityAt F A X := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A _ _ _ _ hn X hX
    by_cases hEll : IsEllipticElement X
    · intro Γ hΓ hfin hcomm ψ B hB μ _ _ μG _ μH _ _ ν hν hconv
      have : Γ.Normal := Subgroup.Normal.of_commutator_le Aˣ hcomm
      exact subgroupEllipticRegularOrbitalFourierRegularity F A Γ hΓ
        (hHowe F A Γ hΓ hfin hcomm) ψ B hB μ X hX hEll μG μH ν hν hconv
    · obtain ⟨e, he, hXe, hnc⟩ := (not_isEllipticElement_iff X).1 hEll
      have hXM : X ∈ Subalgebra.centralizer F ({e} : Set A) :=
        (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 hXe
      have : IsSemisimpleRing (Subalgebra.centralizer F ({e} : Set A)) :=
        IdempotentCentralizer.isSemisimpleRing_centralizer F he
      have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
      have hlt : finrank F (Subalgebra.centralizer F ({e} : Set A)) < n :=
        hn ▸ IdempotentCentralizer.finrank_centralizer_lt F hnc
      have hreg := IdempotentCentralizer.mem_regularSet_centralizer he ⟨X, hXM⟩ hX
      exact subgroupOrbitalFourierDescent F A e he ⟨X, hXM⟩ hX (ih _ hlt _ rfl _ hreg)

theorem subgroupOrbitalFourierRegularityFromHowe :
    SubgroupOrbitalFourierRegularityFromHoweStatement.{u, v} :=
  fun hHowe F _ _ _ _ _ A _ _ _ _ X hX =>
    subgroupOrbitalFourierRegularityAt_of_finrank_eq hHowe F _ A rfl X hX

end Langlands.HarmonicAnalysis
