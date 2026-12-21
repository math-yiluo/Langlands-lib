import Langlands.Global.HeckeCharacter
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Detection of Hecke characters at degree-one places -/

open Langlands.Global Filter

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- A Hecke character trivial on the local multiplicative groups at almost
all places of prime absolute norm is trivial. -/
def DegreeOneHeckeStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (χ : HeckeCharacter K),
    (∀ᶠ v : FinitePlace K in cofinite, v.asIdeal.absNorm.Prime → χ.finiteComponent v = 1) →
      χ = 1

end Langlands.Stabilization.Ordinary.Local
