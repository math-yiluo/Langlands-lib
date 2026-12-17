import Langlands.Ngo.DeltaCodimension.RootStratum
import Langlands.Ngo.DeltaCodimension.KummerSeries

/-! # Monodromy labels for root valuation strata -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation
open scoped Langlands.Ngo.Local

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]

/-- The rotation on the cover of degree the order of `w`, obtained from a
rotation at level the order of the Weyl group. -/
def rootRotation (P : RootDatum ι X Y) (ξ : k) (w : P.weylGroup) : k :=
  ξ ^ (Nat.card P.weylGroup / orderOf w)

/-- At a geometric cameral lift the chosen inertia element has image `w`
and the normalized root valuations are `m i / orderOf w`. -/
def HasCameralLabel [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X]
    {P : RootDatum ι X Y} (F : ToralGenerators k P) (a : Fin (finrank ℤ X) → PowerSeries k)
    (σ : Local.Inertia k) (w : P.weylGroup) (m : ι → ℕ) : Prop :=
  ∃ x : toralAlgebra k X →ₐ[k] Local.GeometricClosure k,
    Local.IsCameralLift (invariantArc F a) x ∧
    ∃ h : Local.HasFreeOrbit (LaurentSeries k) (toralAction k P) x,
      Local.cameralMonodromy P x h σ = w ∧
      ∀ i, HasScaledOrder (orderOf w) (m i) (x (toralLinear k (P.root i)))

/-- A lift over the regular generic point has coordinates in the integral
Kummer series of its monodromy field, with the required coefficient twist. -/
def CameralSeriesStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (ξ : k) (σ : Local.Inertia k),
    IsPrimitiveRoot ξ (Nat.card P.weylGroup) → Local.ActsBy k σ (Nat.card P.weylGroup) ξ →
    ∀ a : toralInvariants k P →ₐ[k] PowerSeries k, a (rootDiscriminant k P) ≠ 0 →
    ∀ x, Local.IsCameralLift a x →
    ∀ h : Local.HasFreeOrbit (LaurentSeries k) (toralAction k P) x,
    let w := Local.cameralMonodromy P x h σ
    let ζ := rootRotation P ξ w
    ∀ E : KummerSeries k (orderOf w) σ ζ,
      ∃ y ∈ twistedArcs (Local.lieAction k P w) ζ,
        (∀ p, x p = E.embed (toralArc y p)) ∧
        ∃ m, y ∈ cartanStratum (rootForm k P) (Local.lieAction k P w) ζ m

/-- With compatible primitive rotations, the quotient image equals the locus
defined by monodromy and the geometric root valuations. -/
def RootLabelStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (ξ : k) (σ : Local.Inertia k),
    IsPrimitiveRoot ξ (Nat.card P.weylGroup) → Local.ActsBy k σ (Nat.card P.weylGroup) ξ →
    ∀ w : P.weylGroup, let ζ := rootRotation P ξ w
    IsPrimitiveRoot ζ (orderOf w) ∧ Local.ActsBy k σ (orderOf w) ζ ∧
    ∀ (F : ToralGenerators k P) (a : Fin (finrank ℤ X) → PowerSeries k) (m : ι → ℕ),
      a ∈ rootStratum F w ζ m ↔ HasCameralLabel F a σ w m

end Langlands.Ngo.DeltaCodimension
