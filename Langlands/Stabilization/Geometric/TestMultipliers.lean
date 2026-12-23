import Langlands.Stabilization.Geometric.OrbitalNormalizations
import Langlands.Stabilization.Geometric.GeometricLocalization
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Multipliers for variation on semisimple parts -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V}

/-- The locus in the height domain lying over a geometric semisimple part. -/
def GlobalCentralTorus.Character.heightLocus (ζ : Z.Character) (V : Finset (Place F))
    (p : ζ.Part V) : Set (Z.Domain V) :=
  GeometricTests.forgetHeight Z V ⁻¹' ζ.locus V p

namespace DistributionBasis

variable {D : DistributionBasis ζ V T}

/-- Pointwise multipliers preserving the test space and constant on all
ordinary conjugacy classes in each normalized regular stable sum. -/
structure StableMultipliers (N : D.RegularNormalization) where
  R : Subalgebra ℂ (Z.Domain V → ℂ)
  closed : ∀ (a : R) (f : T.space), a.val * f.val ∈ T.space
  regular : ∀ (a : R) (δ : ζ.RegularStableClass V), ∃ c : ℂ,
    ∀ (i : ↥δ.orbits) (g : Z.domain V ((N.lifts δ).component i)),
      a.val ⟨_, g⁻¹ * (N.lifts δ).point i * g⟩ = c

namespace StableMultipliers

variable {N : D.RegularNormalization} (M : D.StableMultipliers N)

/-- Pointwise action on a test. -/
def act (a : M.R) (f : T.space) : T.space := ⟨a.val * f.val, M.closed a f⟩

/-- Separation of distinct geometric semisimple parts on the height domain. -/
def Separates : Prop :=
  ∀ p q : ζ.Part V, p ≠ q → ∃ a : M.R,
    Set.EqOn a.val 1 (ζ.heightLocus V p) ∧ Set.EqOn a.val 0 (ζ.heightLocus V q)

/-- A multiplier vanishing along the part annihilates the distribution
when raised to a sufficiently high power. The order may depend on the
individual distribution and multiplier. -/
def FiniteOrder : Prop :=
  ∀ (γ : D.Γ) (a : M.R), Set.EqOn a.val 0 (ζ.heightLocus V γ.1) →
    ∃ n : ℕ, ∀ f : T.space, D.invariant γ (M.act (a ^ n) f) = 0

end StableMultipliers

/-- Admissible tests realizing the germ of each test along an admissible
part, with the same stable nullity implication as for stable cutoffs. -/
def AdmissibleGerms (D : DistributionBasis ζ V T) : Prop :=
  ∀ p : ζ.Part V, GeometricRange.elliptic.allowed p → ∀ f : T.space, ∃ g ∈ T.adm,
    Disjoint (T.support (f - g)) (ζ.locus V p) ∧ (f ∈ D.stablyNull → g ∈ D.stablyNull)

end DistributionBasis

/-- Local variation as used in the geometric part of Lemma 7.2 of STF I.
The elliptic conclusion requires control of admissible supports. -/
def TestMultipliersStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F) (Z : GlobalCentralTorus G)
    (ζ : Z.Character) (V : Finset (Place F)) (T : GeometricTests ζ V)
    (D : DistributionBasis ζ V T) (N : D.RegularNormalization) (M : D.StableMultipliers N),
    M.Separates → M.FiniteOrder →
      D.LocalVariation .orbital ∧ (D.AdmissibleGerms → D.LocalVariation .elliptic)

end Langlands.Stabilization.Geometric
