import Langlands.Endoscopy.Weighted.EllipticRootFamily
import Langlands.Endoscopy.Weighted.UnramifiedCover

/-! # Absolute Galois actions on the full elliptic families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Nonstandard

universe u
variable {k Γ : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
  {D K B : BasedDatum.{0,0,0}}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : EllipticRootBase D K B Γ E} {X : EndoscopicLifts (DualTorus D)}
  {π : UnramifiedQuotient k Γ}

abbrev TorusPlacedDual.Pinning (M : TorusPlacedDual D Γ) (π : UnramifiedQuotient k Γ) :=
  UnramifiedPinning π M.datum M.action

/-- The fixed centre in common torus coordinates for the absolute action. -/
def TorusPlacedDual.absolute (M : TorusPlacedDual D Γ) (m : M.Pinning π) :=
  m.fixed.map M.placement.onTorus

namespace PlacedInduction
variable (P : PlacedInduction D Γ X)

/-- The two initial groups and the entire family of induced groups. -/
structure Pinnings (π : UnramifiedQuotient k Γ) where
  G : P.G.onTorusData.Pinning π
  M : P.M.onTorusData.Pinning π
  M' : P.M'.onTorusData.Pinning π
  Gs : ∀ q, (P.Gs q).onTorusData.Pinning π

variable {P}

def Pinnings.Centers (p : P.Pinnings π) : Prop :=
  X.fixedG = P.G.onTorusData.absolute p.G ⊓ twistFixed D P.θ ∧
  X.fixedM = P.M.onTorusData.absolute p.M ⊓ twistFixed D P.θ ∧
  X.M' = P.M'.onTorusData.absolute p.M' ∧
  ∀ q, X.induced q = (P.Gs q).onTorusData.absolute (p.Gs q)

end PlacedInduction

namespace EllipticRootFamily
variable (F : EllipticRootFamily S)

/-- Pinnings for both expansions and the barred cover before taking Levi subgroups. -/
structure Pinnings (π : UnramifiedQuotient k Γ) where
  twisted : S.P.Pinnings π
  action : StarAction Γ D
  ambient : S.P.G = ⟨D, DualPlacement.ambient D, action⟩
  barAction : StarAction Γ K
  scAction : StarAction Γ B
  G : UnramifiedPinning π K barAction
  Gsc : UnramifiedPinning π B scAction
  cover : Gsc.pinned.group ⟶ G.pinned.group
  index : B.I ≃ K.I
  derived : Gsc.IsCover G cover S.j.toIntLinearMap index
  fixed : ∀ y, y ∈ LinearMap.range S.i.toIntLinearMap ↔ diagramTwist (D := D) S.P.θ.val y = y
  injective : Function.Injective S.i
  Mε : S.Mε.Pinning π
  R : S.R.Pinning π
  L : ∀ L, (F.bar L).G.Pinning π
  barred : ∀ L, (F.bar L).P.Pinnings π
  epsilon : ∀ q l, (F.eps q l).G.Pinning π

variable {F}

/-- The fixed centres in the two expansions and the coroot map for the
barred simply connected cover, all in the original coordinates. -/
structure Pinnings.Centers (p : F.Pinnings π) : Prop where
  twisted : p.twisted.Centers
  barred : ∀ L, (p.barred L).Centers
  Mε : S.Mε.fixed = S.Mε.absolute p.Mε
  R : S.R.fixed = S.R.absolute p.R
  L : ∀ L, (F.bar L).G.fixed = (F.bar L).G.absolute (p.L L)
  epsilon : ∀ q l, (F.eps q l).G.fixed = (F.eps q l).G.absolute (p.epsilon q l)
  coroots : ∀ i, S.j (B.datum.coroot i) = K.datum.coroot (p.index i)
  action : ∀ γ y, S.j ((p.scAction γ).val.coweightEquiv.symm y) =
    (p.barAction γ).val.coweightEquiv.symm (S.j y)

end EllipticRootFamily

/-- The two full families use exactly the fixed centres of the pinned groups. -/
def PinnedRootFamilyStatement (k Γ : Type) [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    (D K B : BasedDatum.{0,0,0}) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (π : UnramifiedQuotient k Γ) (S : EllipticRootBase D K B Γ E)
    (F : EllipticRootFamily S) (p : F.Pinnings π), p.Centers

end Langlands.Endoscopy.Weighted
