import Langlands.Endoscopy.MW.CentralFibre

/-! # Transport of the geometric twisted centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

universe u

namespace CentralFibre
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (p : SplitPinning G) (q : SplitPinning H) (α : G ≅ G) (β : H ≅ H)

abbrev Origins := Fibre (rationalPoints.mapEquiv α) (pinned p α)
abbrev Centre := Classes (rationalPoints.mapEquiv α) (pinned p α)

/-- A correction of `E` carrying the source pinning to the target pinning. -/
def Aligns (E : G ≅ H) (g : rationalPoints H) : Prop :=
  ∃ a : p.Iso q, a.groupIso = E ≪≫ H.innerIso g

/-- The left-coordinate map `x ↦ E(x)s`, followed by twisted conjugation by `g`. -/
def corrected (E : G ≅ H) (s g : rationalPoints H) (x : rationalPoints G) : rationalPoints H :=
  g * (rationalPoints.mapEquiv E x * s) * (rationalPoints.mapEquiv β g)⁻¹

/-- All corrections carrying the pinnings must induce the given map on classes. -/
def Carries (E : G ≅ H) (s : rationalPoints H) (c : Centre p α → Centre q β) : Prop :=
  ∀ g, Aligns p q E g → ∀ x : Origins p α,
    ∃ y : Origins q β, y.val = corrected β E s g x.val ∧ c (classOf x) = classOf y

end CentralFibre
open CentralFibre

/-- A unique transport on the twisted centre for a given two-sided comparison.
It respects composition and is unchanged by inner correction of that comparison. -/
def CentralTransportStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (E : G ≅ H),
    (∃ g, Aligns p q E g) ∧
    (∀ g h, Aligns p q E g → Aligns p q E h → g * h⁻¹ ∈ Subgroup.center (rationalPoints H)) ∧
    ∀ (α : G ≅ G) (β : H ≅ H) (s : rationalPoints H), α ≪≫ E = E ≪≫ adjointAt β s →
      (∃! c : Centre p α ≃ Centre q β, Carries p q α β E s c) ∧
      (∀ g, Aligns p q E g → ∃ e : Origins p α ≃ Origins q β,
        ∀ x, (e x).val = corrected β E s g x.val) ∧
      ∀ c, Carries p q α β E s c →
        (∀ v : rationalPoints H, Carries p q α β (E ≪≫ H.innerIso v)
          (v * s * (rationalPoints.mapEquiv β v)⁻¹) c) ∧
        ∀ {J : GroupScheme (Spec (CommRingCat.of k))}
          [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
          (r : SplitPinning J) (φ : J ≅ J) (D : H ≅ J) (t : rationalPoints J),
          β ≪≫ D = D ≪≫ adjointAt φ t → ∀ d, Carries q r β φ D t d →
          Carries p r α φ (E ≪≫ D) (rationalPoints.mapEquiv D s * t) (d ∘ c)

end Langlands.Endoscopy.MW
