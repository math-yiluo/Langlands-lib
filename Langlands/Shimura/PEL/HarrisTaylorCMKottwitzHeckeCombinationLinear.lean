import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunction

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.Shimura.CompactOpenLevel
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra)

/-- A finite combination of double cosets at compact open level is additive and
homogeneous in its coefficients. Mapping the coefficients along `k → k'` gives
the same element of the Hecke algebra over `R` in a compatible scalar tower.
These are coefficient identities for the finite sum `levelHeckeCombination`. -/
def LevelHeckeCombinationLinearStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Kc : CompactOpenLevel G)
    {k : Type} [CommRing k] (k' : Type) [CommRing k'] [Algebra k k'] (R : Type) [CommRing R]
    [Algebra k R] [Algebra k' R] [IsScalarTower k k' R] (s : Finset G) (c₁ c₂ : G → k) (a : k),
    levelHeckeCombination Kc R s (c₁ + c₂) =
        levelHeckeCombination Kc R s c₁ + levelHeckeCombination Kc R s c₂ ∧
      levelHeckeCombination Kc R s (a • c₁) =
        algebraMap k R a • levelHeckeCombination Kc R s c₁ ∧
      levelHeckeCombination Kc R s (fun g => algebraMap k k' (c₁ g)) =
        levelHeckeCombination Kc R s c₁

/-- On a left module over the level Hecke algebra with compatible `R`-scalars,
the operator of `a * b` is the action of `b` followed by the action of `a`.
The operator of `a ^ m` is the `m`th power of the operator of `a`. -/
def LevelHeckeActionMultiplicativeStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Kc : CompactOpenLevel G)
    (R : Type) [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    [Module (LevelHeckeAlgebra R Kc.subgroup) M]
    [IsScalarTower R (LevelHeckeAlgebra R Kc.subgroup) M]
    (a b : LevelHeckeAlgebra R Kc.subgroup) (m : ℕ),
    DistribSMul.toLinearMap R M (a * b) =
        DistribSMul.toLinearMap R M a ∘ₗ DistribSMul.toLinearMap R M b ∧
      DistribSMul.toLinearMap R M (a ^ m) = DistribSMul.toLinearMap R M a ^ m

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
