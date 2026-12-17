import Langlands.Ngo.DeltaCodimension.CameralLabel

/-! # The orbit partition and conductor -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation
open scoped Langlands.Ngo.Local

/-- Every generically regular arc has a label, and the full set of labels
on that arc is a single Weyl orbit. -/
def RootPartitionStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ ξ : k, IsPrimitiveRoot ξ (Nat.card P.weylGroup) →
    ∀ (F : ToralGenerators k P) (a : Fin (finrank ℤ X) → PowerSeries k),
    let S := fun w m => rootStratum F w (rootRotation P ξ w) m
    (invariantArc F a (rootDiscriminant k P) ≠ 0 ↔ ∃ w m, a ∈ S w m) ∧
    ∀ w m, a ∈ S w m → ∀ v n, a ∈ S v n ↔
      ∃ g : P.weylGroup, v = g⁻¹ * w * g ∧ ∀ i, n i = m (P.weylGroupToPerm g i)

/-- On the stratum, the full cameral conductor is the fixed space defect
of the designated Weyl element, independently of the lift. -/
def StratumConductorStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ ξ : k, IsPrimitiveRoot ξ (Nat.card P.weylGroup) →
    ∀ (F : ToralGenerators k P) (w : P.weylGroup) (m : ι → ℕ),
    ∀ a ∈ rootStratum F w (rootRotation P ξ w) m, ∀ x, Local.IsCameralLift (invariantArc F a) x →
    ∀ h : Local.HasFreeOrbit (LaurentSeries k) (toralAction k P) x,
      Local.cameralConductor P x h = conductor (Local.lieAction k P w)

end Langlands.Ngo.DeltaCodimension
