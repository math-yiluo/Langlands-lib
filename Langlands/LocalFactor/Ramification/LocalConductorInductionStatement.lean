import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Langlands.LocalFactor.Ramification.LocalGalois
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# Conductors of finite induction over local fields of positive characteristic

This module states the Artin and Swan conductor formulas for a representation
coinduced from `Gal(L/E)` to `Gal(L/K)`, where `K` is a nonarchimedean local field
of prime characteristic `p`, `L/K` is finite Galois and `E` lies between them.
The different exponent of `E/K` on the supplied integer rings enters both
formulas (Serre, *Local Fields*, VI §2, Proposition 4 and its corollary).
-/

open IsLocalRing ValuativeRel
open scoped Langlands.ClassFieldTheory.Local

namespace Langlands.Ramification.Local

universe uK uE uL uA uV

/-- The Artin and Swan conductor formulas for finite induction over a local field of
positive characteristic, using the different of the intermediate extension.
Some `δ` is the exponent of the different of `𝒪[K] → S.Integers`, and for every
finite-dimensional representation `ρ` of `Gal(L/E)` over a field of characteristic
different from `p`, the coinduced representation satisfies
`a_K(ρ↑) = f (a_E(ρ) + δ dim V)` and `sw_K(ρ↑) = f (sw_E(ρ) + (δ + 1 - e) dim V)`.
See Serre, *Local Fields*, VI §2, Proposition 4 and its corollary. -/
def PositiveCharFiniteConductorInductionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type uK) [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (E : Type uE) [Field E] [Algebra K E] [FiniteDimensional K E]
    (L : Type uL) [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [FiniteDimensional K L] [IsGalois K L]
    (S : LocalField.TopologicalData K E) (T : LocalField.TopologicalData K L),
    letI := S.topology
    letI := S.valuativeRel
    letI := S.valuativeExtension
    letI := S.localField
    let e := ClassFieldTheory.Local.localRamificationFactor K E
    let f := ClassFieldTheory.Local.localResidueDegree K E
    ∃ δ : ℕ, differentIdeal (𝒪[K]) S.Integers = maximalIdeal S.Integers ^ δ ∧
      ∀ (A : Type uA) [Field A] (V : Type uV) [AddCommGroup V] [Module A V]
        [FiniteDimensional A V] (_ : ringChar A ≠ p)
        (ρ : Representation A (L ≃ₐ[E] L) V),
        let φ := AlgEquiv.restrictScalarsHom (S := E) (A := L) K
        let ρ' := Representation.coind φ ρ
        artinConductor T K ρ' =
            (f : ℚ) * (artinConductor T E ρ + (δ : ℚ) * Module.finrank A V) ∧
          swanConductor T K ρ' =
            (f : ℚ) * (swanConductor T E ρ + ((δ : ℚ) + 1 - e) * Module.finrank A V)

end Langlands.Ramification.Local
