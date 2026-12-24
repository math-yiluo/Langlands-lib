import Langlands.Galois.Local.SeparableInertiaDefinitions
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint
import Langlands.GroupScheme.IntegralModel.CharacterValuationBound
import Langlands.GroupScheme.Reductive.BaseChange

/-! # The Lie lattice stabilizer over a separable closure -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "K" F => SeparableClosure F
local notation "O" F => sepClosureIntegers F

/-- The integral group is obtained by extension of scalars from a reductive
model over the local field's integers. The generic identification over the
separable closure is unrestricted. -/
def HasReductiveDescent (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of (K F)))}
    (M : IntegralModel (O F) (K F) G) : Prop :=
  letI : Algebra ↥𝒪[F] (O F) := Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := sepClosureValuation F)
  ∃ G₀ : GroupScheme (Spec (CommRingCat.of ↥𝒪[F])), IsReductive G₀ ∧
    Nonempty ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] (O F))).obj G₀ ≅ M.group)

/-- For models with reductive descent, the integral subgroup is the stabilizer
of the Lie lattice inside the subgroup with unit character values. -/
def SeparableLatticeStabilizerStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of (K F)))}
    [IsAffineHom G.X.hom] (M : IntegralModel (O F) (K F) G), HasReductiveDescent F M →
    ∀ s : rationalPoints G, s ∈ M.integralPoints ↔
      (∀ χ : rationalCharacters G, ((rationalCharacterEval χ s : (K F)ˣ) : K F) ∈ O F) ∧
      ∀ X, GenericLie.adjoint (O F) s X ∈ M.lieLattice ↔ X ∈ M.lieLattice

end Langlands.Endoscopy.Weighted
