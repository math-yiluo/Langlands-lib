import Langlands.TraceFormula.AdelicHaarNormalization
import Langlands.TraceFormula.AdelicFactorizationTopology
import Langlands.Global.AdelicLocalDensity
import Langlands.Global.AdelicLocalFinitenessStatement

/-! # Finite levels for smooth compactly supported adelic tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Singular

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- A single function on the entire finite product of completions at `T`,
extended using the unit indicators away from `T`. -/
def jointLevelTest {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (U : ∀ v, Subgroup (PlaceGroupPoints F G v)) (T : Finset (Place F))
    (g : (∀ v : T, PlaceGroupPoints F G v) → ℂ) : AdelicGroupPoints F G → ℂ :=
  (awayUnitAdelicSubgroup F T U : Set (AdelicGroupPoints F G)).indicator
    (g ∘ finiteSetProjection F G T)

/-- Uniform bounds on the support and the away kernel, and exact reconstruction
of every smooth compactly supported test at all sufficiently large levels. -/
def JointLevelStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {U : ∀ v, Subgroup (PlaceGroupPoints F G v)} {S : Finset (Place F)},
    AdelicHaarFactors F G U S →
    (∀ K : Set (AdelicGroupPoints F G), IsCompact K →
      ∀ᶠ T : Finset (Place F) in atTop, K ⊆ awayUnitAdelicSubgroup F T U) ∧
    (∀ W ∈ 𝓝 (1 : AdelicGroupPoints F G), ∀ᶠ T : Finset (Place F) in atTop,
      ∀ y ∈ awayUnitAdelicSubgroup F T U, y ∈ awayKernel F G T → y ∈ W) ∧
    ∀ φ : AdelicGroupPoints F G → ℂ, IsAdelicTestFunction F G φ →
      ∀ᶠ T : Finset (Place F) in atTop, S ⊆ T ∧ (∀ w, Sum.inl w ∈ T) ∧
        let g := φ ∘ finiteSetInsertion F G T
        Continuous g ∧ HasCompactSupport g ∧ jointLevelTest U T g = φ

end Langlands.Stabilization.Singular
