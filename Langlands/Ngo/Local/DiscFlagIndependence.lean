import Langlands.Ngo.Local.DiscBorelCodimension
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing

/-! # Extending the coefficients of independent flag directions -/

universe u
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie

namespace Langlands.Ngo.Local

/-- Independence modulo the Iwahori Lie lattice survives every extension
of the coefficient field, using one common power to clear all poles. -/
def DiscFlagIndependenceStatement : Prop :=
  ∀ {k L F : Type u} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F]
    [Algebra (PowerSeries L) F] [IsScalarTower k (PowerSeries L) F]
    [IsFractionRing (PowerSeries L) F]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {n : ℕ} (C : FiniteCoordinates G n)
    {s : ℕ} (z : Fin s → Additive (lieKernel G F)),
    let P := Dynamic.parabolic p.positiveGm
    let i := IsScalarTower.toAlgHom k (PowerSeries L) F
    let W := (P.lie L).map (C.equiv (.of k L)).toLinearMap
    (∀ (b : Fin s → L) (x : Fin n → PowerSeries L),
      PowerSeries.constantCoeff ∘ x ∈ W →
      (∑ l, i (PowerSeries.C (b l)) • C.equiv (.of k F) (z l)) = i ∘ x → b = 0) →
    ∃ (h : ℕ) (y : Fin s → Fin n → PowerSeries L),
      (∀ l, i ∘ y l = i PowerSeries.X ^ h • C.equiv (.of k F) (z l)) ∧
      ∀ {M : Type u} [Field M] [Algebra k M] (f : L →ₐ[k] M),
        let W' := (P.lie M).map (C.equiv (.of k M)).toLinearMap
        ∃ v : (Fin s → M) →ₗ[M] (Fin n → PowerSeries M),
          (∀ l, v (Pi.single l 1) = PowerSeries.mapAlgHom f ∘ y l) ∧
          ∀ b x, PowerSeries.constantCoeff ∘ x ∈ W' →
            (PowerSeries.X : PowerSeries M) ^ h • x = v b → b = 0

end Langlands.Ngo.Local
