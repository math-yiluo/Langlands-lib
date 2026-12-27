import Langlands.Stabilization.Local.WeightedReal.KRealGerms

/-! # Restricting the regular orbital values used in local comparison -/

noncomputable section

open Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {K : MW.KSpace} (C : KOrbital.Data K) (O : Set K.points)
  (S : Set (Σ i, Regular (K.θ i)))

/-- Families which vanish at every selected regular index, for example
at all Levi indices that are also strongly regular in the ambient group. -/
def kZeroOn : Submodule ℂ ((Σ i, Regular (K.θ i)) → ℂ) where
  carrier := {v | ∀ p ∈ S, v p = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hv hw p hp => by rw [Pi.add_apply, hv p hp, hw p hp, zero_add]
  smul_mem' := fun a _ hv p hp => by rw [Pi.smul_apply, hv p hp, smul_zero]

/-- The kernel on measured tests of the selected regular orbital evaluations. -/
def kTestKernel := (kZeroOn S).comap (kRegularValues C)

/-- Vanishing of the selected regular orbital values locally over `O`. -/
def kLocalKernel := (kRegularNull C O ⊔ kZeroOn S).comap (kRegularValues C)

/-- Localizing the regular restriction in MW V.1.11. The kernel splits
as a sum of the full germ kernel and the global restriction kernel.
The geometric obstruction to using the restricted germ is thus global. -/
def KRealRestrictionStatement : Prop :=
  ∀ (K : MW.KSpace) (C : KOrbital.Data K) (O : Set K.points)
    (S : Set (Σ i, Regular (K.θ i))),
    kLocalKernel C O S = LinearMap.ker (kRegularGerm C O) ⊔ kTestKernel C S ∧
    ∀ d : geomOver C O ⊗[ℂ] DualMes C,
      (∀ f g : KOrbital.I C ⊗[ℂ] Mes C, f - g ∈ kLocalKernel C O S →
        kLocalPairing C O d f = kLocalPairing C O d g) ↔
      kTestKernel C S ≤ LinearMap.ker (kLocalPairing C O d)

#check KRealRestrictionStatement

end Langlands.Stabilization.Local.WeightedReal
