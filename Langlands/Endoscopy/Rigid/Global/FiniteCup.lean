import Langlands.Endoscopy.Rigid.Global.IdentityPairing
import Langlands.Endoscopy.Rigid.Global.KummerComparison
import Langlands.Endoscopy.Rigid.Global.FiniteClasses

/-! # The finite cup product for the identity of the band

This combines the Kummer coboundary and the identity cycle of Kaletha,
*Global rigid inner forms*, §§3.2–3.3. The input is the image of a
finite two-cocycle in the geometric place ratios.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open Galois

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- A normalized finite cocycle in place ratios, with the cocycle law
written after inflation in the first argument. -/
structure RatioCocycle where
  a : i.level.Quot → i.level.Quot → i.PlaceRatios ι
  one : ∀ r, a 1 r = 1
  cocycle : ∀ (σ : Γ) q r, σ • a q r * a (i.quotient σ) (q * r) =
    a (i.quotient σ * q) r * a (i.quotient σ) q

/-- A normalized choice of roots whose powers form a finite cocycle. -/
abbrev RatioLift := KummerLift i.quotient (i.PlaceRatios ι) i.level.order.val

variable {ι i}

namespace RatioLift

/-- Contract the Kummer coboundary against the identity cycle. -/
def finiteCup (d : i.RatioLift ι) (b : i.PlacesAbove ι) : LevelCocycle ι i :=
  ⟨d.cup (identityPairing b),
   d.continuous_cup _ i.locallyConstant_quotient PlaceRatios.locallyConstant_smul⟩

theorem finiteCup_change (d : i.RatioLift ι) (b c : i.PlacesAbove ι) :
    d.finiteCup b = d.finiteCup c := by
  apply Subtype.ext
  change d.cup (identityPairing b) = d.cup (identityPairing c)
  rw [identityPairing_change b c]

theorem class_eq {d e : i.RatioLift ι} (t : KummerLift.Change d e) (b c : i.PlacesAbove ι) :
    (d.finiteCup b).toClass = (e.finiteCup c).toClass := by
  rw [finiteCup_change e c b]
  apply Quotient.sound
  exact ⟨t.cochain (identityPairing b),
    t.continuous_cochain _ i.locallyConstant_quotient PlaceRatios.locallyConstant_smul,
    t.cochain_spec _⟩

end RatioLift

/-- Admissibility ensures the availability of a reference place. -/
theorem Admissible.nonempty_places (hi : i.Admissible ι) : Nonempty (i.PlacesAbove ι) := by
  obtain ⟨v, hv, _⟩ := hi.2.2.2.2.2.2 1
  exact ⟨i.placeAt ι 1 ⟨v, hv⟩⟩

namespace RatioCocycle

/-- Choose roots in geometric place ratios. -/
def lift (x : i.RatioCocycle ι) : i.RatioLift ι :=
  KummerLift.ofSurjective i.quotient (PlaceRatios.pow_surjective _ i.level.order.pos)
    x.a x.one x.cocycle

theorem lift_pow (x : i.RatioCocycle ι) (q r : i.level.Quot) :
    x.lift.root q r ^ i.level.order.val = x.a q r :=
  KummerLift.ofSurjective_pow _ _ _ _ _ _ _

/-- The finite band class attached to a ratio cocycle at an admissible level. -/
def finiteClass (x : i.RatioCocycle ι) (hi : i.Admissible ι) : LevelH2 ι i :=
  (x.lift.finiteCup (Classical.choice hi.nonempty_places)).toClass

/-- Any normalized choice of roots and any reference place give this class. -/
theorem finiteClass_eq (x : i.RatioCocycle ι) (hi : i.Admissible ι)
    (d : i.RatioLift ι) (hd : ∀ q r, d.root q r ^ i.level.order.val = x.a q r)
    (b : i.PlacesAbove ι) : x.finiteClass hi = (d.finiteCup b).toClass := by
  exact RatioLift.class_eq (KummerLift.Change.ofEq x.lift d
    (fun q r => (x.lift_pow q r).trans (hd q r).symm)) _ b

/-- A finite coboundary in the input does not affect the class. -/
theorem finiteClass_congr {x y : i.RatioCocycle ι} (hi : i.Admissible ι)
    (t : i.level.Quot → i.PlaceRatios ι)
    (ht : ∀ (σ : Γ) q, x.a (i.quotient σ) q * t (i.quotient σ * q) =
      t (i.quotient σ) * (σ • t q) * y.a (i.quotient σ) q) :
    x.finiteClass hi = y.finiteClass hi := by
  refine RatioLift.class_eq (KummerLift.Change.ofSurjective x.lift y.lift
    (PlaceRatios.pow_surjective _ i.level.order.pos) t ?_) _ _
  intro σ q
  rw [lift_pow, lift_pow, ht]

end RatioCocycle

end Langlands.Endoscopy.Rigid.Global.Index
