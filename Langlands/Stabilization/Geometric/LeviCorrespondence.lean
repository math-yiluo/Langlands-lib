import Langlands.Stabilization.Geometric.LeviExtensionSum
import Langlands.Stabilization.Vanishing.LeviObstruction

/-! # Transport of the surviving Levi summands in (10.8) -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

universe u e v w r m s

namespace Langlands.Stabilization.Geometric

/-- The data summed inside the Weyl factor of (10.9) at a fixed Levi of `G`. -/
structure LeviRows where
  Datum : Type w
  finiteDatum : Finite Datum
  weight : Datum → ℂ
  Index : Datum → Type r
  coeff : ∀ d, Index d → ℂ
  value : ∀ d, Index d → ℂ

namespace LeviRows

variable (Y : LeviRows)

def sum : ℂ := ∑ᶠ d, Y.weight d * ∑ᶠ i, Y.coeff d i * Y.value d i

def Supported : Prop := ∀ d, (Function.support fun i => Y.coeff d i * Y.value d i).Finite

end LeviRows

variable {F : Type u} [Field F] [NumberField F] {E : Type e}

/-- The rational Levi maps and the two local families of (6.2) and (9.1)
on a single test. The second family is used only for quasi-split `G`. -/
structure LeviCorrespondence (G : GlobalKGroup F) (D : LeviExtensionSum.{e,v,w,r} E) where
  twist : GlobalQuasiSplitTwist G
  obj : D.Star → GroupScheme (Spec (CommRingCat.of F))
  map : ∀ R, obj R ⟶ twist.star.G
  levi : ∀ R, IsLeviIn (map R)
  I : ∀ R d, D.Index R d → ℂ
  S : ∀ R d, D.Index R d → ℂ

namespace LeviCorrespondence

variable {G : GlobalKGroup F} {D : LeviExtensionSum.{e,v,w,r} E}
    (C : LeviCorrespondence G D)

def matching : Set D.Star := {R | Vanishing.ComesFrom C.twist (C.map R)}

/-- Pointwise identity before the application of Theorem 9.1. -/
def LocalFormula : Prop :=
  ∀ R d i, D.B R d i = C.I R d i - if G.toMultipleGroup.IsQuasiSplit then C.S R d i else 0

/-- Theorem 9.1 on the given family of local values. -/
def VanishingInput : Prop :=
  ∀ R, ¬ Vanishing.ComesFrom C.twist (C.map R) → ∀ d i, C.I R d i = 0

/-- Weyl transport of the individual terms, including the change of
auxiliary stable basis and preservation of the endoscopic weights. -/
structure Transport (R : D.Star) (Y : LeviRows.{w,r}) where
  datum : D.Datum R ≃ Y.Datum
  index : ∀ d, D.Index R d ≃ Y.Index (datum d)
  weight : ∀ d, D.weight R d = Y.weight (datum d)
  coeff : ∀ d i, D.coeff R d i = Y.coeff (datum d) (index d i)
  value : ∀ d i, C.I R d i = Y.value (datum d) (index d i)

/-- Orbit labels for the rationally matching Levis and the proper Levis
of `G`, and the transport within each common class. -/
structure Classes {M : Type m} (a : M → ℂ) (Y : M → LeviRows.{w,r}) where
  P : Type s
  X : P → LeviWeylAction.{s}
  Z : P → LeviWeylAction.{s}
  star : ↥C.matching → P
  inner : M → P
  starLabels : OrbitLabels star (fun p => (X p).levis.Orbit)
  innerLabels : OrbitLabels inner (fun p => (Z p).levis.Orbit)
  relative : ∀ p, Nonempty ((X p).relative.group ≃* (Z p).relative.group)
  starRatio : ∀ R, D.ratio R.val = (X (star R)).ratio
  innerRatio : ∀ j, a j = (Z (inner j)).ratio
  transport : ∀ R j, star R = inner j → Nonempty (C.Transport R.val (Y j))

end LeviCorrespondence

/-- Passage from (10.8) to (10.9) with the correction term of (10.4).
Both new support assertions concern the chosen test. -/
def LeviCorrespondenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {E : Type e}
    {D : LeviExtensionSum.{e,v,w,r} E} (C : LeviCorrespondence G D)
    {M : Type m} (a : M → ℂ) (Y : M → LeviRows.{w,r}),
    C.LocalFormula → C.VanishingInput → Nonempty (C.Classes.{u,e,v,w,r,m,s} a Y) →
    (∀ j, (Y j).Supported) →
    (∀ R d, (Function.support fun i => D.coeff R d i * D.B R d i).Finite) →
    (∀ R d, (Function.support fun i => D.coeff R d i * C.I R d i).Finite) ∧
    (G.toMultipleGroup.IsQuasiSplit →
      ∀ R d, (Function.support fun i => D.coeff R d i * C.S R d i).Finite) ∧
    (∑ᶠ R, D.ratio R * D.aggregate R (D.B R)) =
      (∑ᶠ j, a j * (Y j).sum) -
        if G.toMultipleGroup.IsQuasiSplit then ∑ᶠ R, D.ratio R * D.aggregate R (C.S R) else 0

end Langlands.Stabilization.Geometric
