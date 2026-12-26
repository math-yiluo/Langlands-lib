import Langlands.Endoscopy.TwistedTransferFactor.FixedKernel
import Langlands.Endoscopy.TwistedTransferFactor.DualChart

/-! # Descent of the dual coordinate to the fixed torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme LocalDuality

universe u

namespace FixedTorus

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (θ : T ≅ T)

local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- Restriction of a complex dual point to the cocharacters of the fixed subgroup. -/
def restrict (s : DualPoints ((BC).obj T)) : DualPoints ((BC).obj (subgroup θ)) :=
  pullDual ((BC).map (inclusion θ)) s

/-- Stability of the twisted dual conjugacy class for the Galois action of `T`.
The multiplier is allowed to depend on the Galois element. -/
def GaloisModuloTwist (s : DualPoints ((BC).obj T)) : Prop :=
  ∀ σ, ∃ v : DualPoints ((BC).obj T), ∀ x,
    s (.ofAdd (torusAction F K T σ x)) =
      (s * pullDual ((BC).map θ.hom) v / v) (.ofAdd x)

end FixedTorus

/-- Dual restriction is onto, its fibres are twisted conjugacy classes, and the
fixed points of the dual of the fixed subgroup correspond to Galois-stable classes. -/
def FixedDualStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (θ : T ≅ T),
    let bc := CommGroupScheme.baseChange (algebraBaseMap F K)
    Function.Surjective (FixedTorus.restrict K θ) ∧
    (∀ s t : DualPoints (bc.obj T), FixedTorus.restrict K θ t = FixedTorus.restrict K θ s ↔
      ∃ v, t = s * pullDual (bc.map θ.hom) v / v) ∧
    ∀ s : DualPoints (bc.obj T), FixedTorus.GaloisModuloTwist K θ s ↔
      ∃! κ : fixedDual (torusAction F K (FixedTorus.subgroup θ)),
        κ.val = FixedTorus.restrict K θ s

end Langlands.Endoscopy.TwistedTransferFactor
