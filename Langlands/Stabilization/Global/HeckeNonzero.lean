import Langlands.Stabilization.Global.HeckeFamilyProduct
import Langlands.Stabilization.Global.SupplementaryTraces

/-! # Nonvanishing of the symmetric Hecke action -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global

namespace Langlands.Stabilization.Global

universe z

/-- Continuous real multipliers of the test space separate the identity
from every other point. No separation of distinct points on the same
symmetry orbit is required. -/
def HeckeData.SeparatesIdentity {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : HeckeData.Symmetries F G) : Prop :=
  ∀ x : AdelicGroupPoints F G, x ≠ 1 →
    ∃ u : AdelicGroupPoints F G → ℝ, Continuous u ∧ u x ≠ u 1 ∧
      ∀ f ∈ D.symmetric σ, (fun g => u g • f g) ∈ D.symmetric σ

/-- With trivial central subgroup and a product datum, separation at the
identity suffices for nonvanishing on any nontrivial test representation. -/
def HeckeNonzeroStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G} {S : Finset (Place F)}
    (_ : D.ProductAt σ S) {M : HaarData (AdelicGroupPoints F G)}
    (R : TestAction.{z} M (D.symmetric σ)),
    D.X = ⊥ → D.SeparatesIdentity σ → Nontrivial R.V → ∃ f, R.act f ≠ 0

end Langlands.Stabilization.Global
