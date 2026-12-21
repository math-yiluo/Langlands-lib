import Langlands.Ngo.Support.OccurrenceRange
import Langlands.Algebra.ExteriorAmplitude
import Langlands.AlgebraicGeometry.SchemeCodimension
import Langlands.Geometry.Perverse.SimpleSupport
import Langlands.Geometry.Perverse.LisseHeart
import Langlands.Geometry.Perverse.PerverseSplitting
import Mathlib.CategoryTheory.Retract

/-! # Geometric support estimate from the action on a support piece -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry

universe u

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

/-- A simple quotient of a subobject in the geometric perverse heart. -/
def IsSupportFactor (T K : Heart ℓ X) : Prop :=
  Simple T ∧ ∃ (A : Heart ℓ X) (i : A ⟶ K) (p : A ⟶ T), Mono i ∧ Epi p

/-- The local closed pushforward on an ambient open. We record its nonvanishing
and its exact geometric locus to allow restriction to a smaller open. -/
def LocalSupportSheaf (Z : Set X) (U : X.Opens) (N : Modules ℓ U.toScheme) : Prop :=
  (Z ∩ (U : Set X)).Nonempty ∧ ¬ IsZero N ∧
  (∀ x : U.toScheme, ¬ IsZero ((ProEtale.CondensedQbarGeometricEvaluation.fiber ℓ U.toScheme x).obj N)
    ↔ U.ι x ∈ Z) ∧
  ∃ (W : Scheme.{u}) (i : W ⟶ U.toScheme), IsClosedImmersion i ∧
    Set.range i.base = U.ι ⁻¹' Z ∧ ∃ L : Modules ℓ W,
      ProEtale.IsLocallyFree (coeff ℓ W) L ∧ ¬ IsZero L ∧
      Nonempty (N ≅ (lowerStar (Profinite.padicAlgClRingObj ℓ) i).obj L)

/-- A nonzero local system supported exactly on the indicated closed locus is
a direct factor of the ordinary sheaf on some ambient open meeting the locus. -/
def LocalSupportFactor (Z : Set X) (Y : Modules ℓ X) : Prop :=
  ∃ (U : X.Opens) (N : Modules ℓ U.toScheme), LocalSupportSheaf ℓ Z U N ∧
    Nonempty (Retract N ((upperStar (Profinite.padicAlgClRingObj ℓ) U.ι).obj Y))

/-- Generic local form of a simple perverse sheaf in dimension `z`. -/
def GenericSupportForm (T : Heart ℓ X) (z : ℕ) : Prop :=
  let Y := (ordinary ℓ X (-(z : ℤ))).obj T.obj
  ¬ IsZero Y ∧ ∃ U : X.Opens, LocalSupportSheaf ℓ (closedSupport ℓ T.obj) U
    ((upperStar (Profinite.padicAlgClRingObj ℓ) U.ι).obj Y)

/-- Degree labels refer to the unshifted direct image. -/
def OrdinaryCeiling (C : Db ℓ X) (d : ℕ) : Prop :=
  ∀ n : ℤ, 2 * (d : ℤ) < n → IsZero ((ordinary ℓ X n).obj C)

variable [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0) (C : Db ℓ X)

/-- Perverse degrees containing some simple constituent of exact support `Z`. -/
def supportOccurrences (Z : Set X) : Set ℤ :=
  {n | ∃ T : Heart ℓ X, IsSupportFactor ℓ T ((perverseCohomology ℓ X h n).obj C) ∧
    closedSupport ℓ T.obj = Z}

/-- The splitting required from geometric purity and semisimplicity. -/
def GeometricFactorSplitting : Prop :=
  ∀ (n : ℤ) (T : Heart ℓ X), IsSupportFactor ℓ T ((perverseCohomology ℓ X h n).obj C) →
    Nonempty (Retract (T.obj⟦-n⟧) C)

/-- Geometric Lefschetz symmetry in the chosen summand, after trivializing twists. -/
def SectorSymmetry (s d : ℕ) : Prop :=
  ∀ n : ℤ, Nonempty ((perverseCohomology ℓ X h n).obj C ≅
    (perverseCohomology ℓ X h (2 * ((s : ℤ) + d) - n)).obj C)

/-- The free module of §7.4.10 on the fibre of the support summand. The graded
pieces are identified with ordinary degree `-z` of actual perverse summands at
one point of `Z`. They are indexed by the original perverse degrees. -/
def FreeSupportAction (Z : Set X) (z d δ : ℕ) : Prop :=
  ∃ x ∈ Z, ∃ B : ℤ → Heart ℓ X,
    (∀ n, Nonempty (Retract (B n) ((perverseCohomology ℓ X h n).obj C))) ∧
    (∀ n, (∃ T, IsSupportFactor ℓ T (B n) ∧ closedSupport ℓ T.obj = Z) ↔
      ¬ IsZero (B n)) ∧
    ∃ (V : Type (u+1)) (_ : AddCommGroup V) (_ : Module (PadicAlgCl ℓ) V)
      (_ : Module.Finite (PadicAlgCl ℓ) V),
      Module.finrank (PadicAlgCl ℓ) V = 2 * (d - δ) ∧
      ∃ (M : Type (u+1)) (_ : AddCommGroup M) (_ : Module (PadicAlgCl ℓ) M)
        (_ : Module (ExteriorAlgebra (PadicAlgCl ℓ) V) M)
        (_ : IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) M),
        Nontrivial M ∧ Module.Free (ExteriorAlgebra (PadicAlgCl ℓ) V) M ∧
        ∃ G : ℤ → Submodule (PadicAlgCl ℓ) M, (⨆ n, G n) = ⊤ ∧
          (∀ n, Nonempty (G n ≃ₗ[PadicAlgCl ℓ] (stalk ℓ X x (-(z : ℤ))).obj (B n).obj)) ∧
          ∀ (v : V) (n : ℤ) (m : M), m ∈ G n → (ExteriorAlgebra.ι (PadicAlgCl ℓ) v) • m ∈ G (n - 1)

/-- Reduction of the weak support inequality and equality case. -/
def SupportEstimateStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (s d : ℕ),
    topologicalKrullDim X = (s : ℕ∞) → GeometricFactorSplitting ℓ h C →
    SectorSymmetry ℓ h C s d → OrdinaryCeiling ℓ C d →
    ∀ (Z : Set X) (z δ : ℕ), topologicalKrullDim Z = (z : ℕ∞) →
      schemeCodim Z + (z : ℕ∞) = (s : ℕ∞) →
      (∀ T : Heart ℓ X, Simple T → closedSupport ℓ T.obj = Z → GenericSupportForm ℓ T z) →
      FreeSupportAction ℓ h C Z z d δ → (supportOccurrences ℓ h C Z).Nonempty →
      2 * ((d : ℤ) - δ) ≤ amplitude (supportOccurrences ℓ h C Z) ∧
      schemeCodim Z ≤ (δ : ℕ∞) ∧
      (schemeCodim Z = (δ : ℕ∞) →
        LocalSupportFactor ℓ Z ((ordinary ℓ X (2 * (d : ℤ))).obj C))

end Langlands.Ngo.Support
