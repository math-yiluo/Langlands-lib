import Langlands.Endoscopy.MW.SemiPin

/-! # Semilinear transport of twisted centres -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
universe u

namespace CentralFibre
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  (α : G ≅ G) (β : H ≅ H)

/-- Compatibility with the left and right actions in the two charts. -/
def TwoSided (f : rationalPoints G ≃* rationalPoints H)
    (F : rationalPoints G → rationalPoints H) : Prop :=
  ∀ x y, F (x * y) = f x * F y ∧
    F (x * rationalPoints.mapEquiv α y) = F x * rationalPoints.mapEquiv β (f y)

/-- The indicated representative map induces the map on classes. -/
def Represents [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (α : G ≅ G) (β : H ≅ H)
    (F : rationalPoints G → rationalPoints H) (c : Centre p α → Centre q β) : Prop :=
  ∀ x : Origins p α, ∃ y : Origins q β, y.val = F x.val ∧ c (classOf x) = classOf y

end CentralFibre
open CentralFibre

/-- Once the pinnings are aligned semilinearly, the two-sided map induces
a unique equivalence, unchanged by any further pinning-preserving correction. -/
def SemiCentreStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (σ : k ≃+* k) (α : G ≅ G) (β : H ≅ H)
    (f : rationalPoints G ≃* rationalPoints H) (F : rationalPoints G → rationalPoints H),
    SemiPin p q σ f → TwoSided α β f F →
    (∃ e : Origins p α ≃ Origins q β, ∀ x, (e x).val = F x.val) ∧
    (∃! c : Centre p α ≃ Centre q β, Represents p q α β F c) ∧
    ∀ v : rationalPoints H, SemiPin p q σ (f.trans (rationalPoints.mapEquiv (H.innerIso v))) →
      v ∈ Subgroup.center (rationalPoints H) ∧
      ∀ c, Represents p q α β F c →
        Represents p q α β (fun x => v * F x * (rationalPoints.mapEquiv β v)⁻¹) c

end Langlands.Endoscopy.MW
