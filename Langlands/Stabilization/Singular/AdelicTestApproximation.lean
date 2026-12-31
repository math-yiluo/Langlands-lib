import Langlands.Stabilization.Singular.JointLevel
import Langlands.Stabilization.Singular.OrbitalStage

/-! # Product approximation in a fixed adelic support -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Singular

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Single products of continuous compactly supported local tests at `T`
with the indicated units at all remaining places. -/
def IsLevelProduct {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (U : ∀ v, Subgroup (PlaceGroupPoints F G v)) (T : Finset (Place F))
    (φ : AdelicGroupPoints F G → ℂ) : Prop :=
  ∃ f : ∀ v, PlaceGroupPoints F G v → ℂ,
    (∀ v ∈ T, Continuous (f v) ∧ HasCompactSupport (f v)) ∧
    (∀ v ∉ T, f v = (U v : Set (PlaceGroupPoints F G v)).indicator (fun _ => 1)) ∧
    IsAdelicFactorization F T f U φ

/-- The fixed-support closure contains each smooth test at every large enough
level. Consequently any two distributions continuous at fixed support are
determined there by their values on continuous product tests. -/
def AdelicTestApproximationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {U : ∀ v, Subgroup (PlaceGroupPoints F G v)} {S : Finset (Place F)},
    AdelicHaarFactors F G U S →
    (∀ φ : AdelicGroupPoints F G → ℂ, IsAdelicTestFunction F G φ →
      ∀ᶠ T : Finset (Place F) in atTop, ∃ K : Set (AdelicGroupPoints F G), IsCompact K ∧
        ∃ x : orbitalStage K, (⇑x.val) = φ ∧
          x ∈ closure (Submodule.span ℂ {y : orbitalStage K | IsLevelProduct U T y.val} :
            Set (orbitalStage K))) ∧
    ∀ P Q : (AdelicGroupPoints F G → ℂ) → ℂ,
      (∀ K : Set (AdelicGroupPoints F G), IsCompact K →
        ∃ L R : orbitalStage K →L[ℂ] ℂ, ∀ x, L x = P x.val ∧ R x = Q x.val) →
      (∀ᶠ T : Finset (Place F) in atTop, ∀ φ, IsLevelProduct U T φ → P φ = Q φ) →
      ∀ φ, IsAdelicTestFunction F G φ → P φ = Q φ

end Langlands.Stabilization.Singular
