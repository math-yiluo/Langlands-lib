import Langlands.Endoscopy.Nonstandard.PairedRootData
import Mathlib.Basic.Complex.Basic

/-! # The root datum cut out by a dual torus point -/

noncomputable section

namespace Langlands.Ngo

open Langlands.Endoscopy.Nonstandard Multiplicative

universe u v w

variable (D : BasedDatum) (κ : Multiplicative D.Y →* ℂˣ)

/-- Indices of dual roots trivial on `κ`. -/
abbrev KappaRoot := {i : D.I // κ (ofAdd (D.datum.coroot i)) = 1}

private def kappaReflect (i j : KappaRoot D κ) : KappaRoot D κ :=
  ⟨D.datum.reflectionPerm i.val j.val, by
    rw [← D.datum.reflectionPerm_coroot, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow,
      i.property, j.property, one_zpow, div_one]⟩

/-- The endoscopic root datum on the original lattices, before choosing simple roots. -/
def kappaRootDatum : RootDatum (KappaRoot D κ) D.X D.Y where
  toLinearMap := D.datum.toLinearMap
  root := (Function.Embedding.subtype _).trans D.datum.root
  coroot := (Function.Embedding.subtype _).trans D.datum.coroot
  root_coroot_two i := D.datum.root_coroot_two i.val
  reflectionPerm i := {
    toFun := kappaReflect D κ i
    invFun := kappaReflect D κ i
    left_inv j := Subtype.ext (D.datum.reflectionPerm_self i.val j.val)
    right_inv j := Subtype.ext (D.datum.reflectionPerm_self i.val j.val) }
  reflectionPerm_root i j := D.datum.reflectionPerm_root i.val j.val
  reflectionPerm_coroot i j := D.datum.reflectionPerm_coroot i.val j.val

@[simp] theorem kappaRootDatum_root (i : KappaRoot D κ) :
    (kappaRootDatum D κ).root i = D.datum.root i.val := rfl

@[simp] theorem kappaRootDatum_coroot (i : KappaRoot D κ) :
    (kappaRootDatum D κ).coroot i = D.datum.coroot i.val := rfl

@[simp] theorem kappaRootDatum_reflectionPerm (i j : KappaRoot D κ) :
    ((kappaRootDatum D κ).reflectionPerm i j).val = D.datum.reflectionPerm i.val j.val := rfl

instance kappaRootDatum_isReduced : (kappaRootDatum D κ).IsReduced where
  eq_or_eq_neg i j := D.reduced.eq_or_eq_neg i.val j.val

/-- Equip the subsystem with a base on the same character and cocharacter lattices. -/
def kappaDatum (b : (kappaRootDatum D κ).Base) : BasedDatum where
  I := KappaRoot D κ
  X := D.X
  Y := D.Y
  datum := kappaRootDatum D κ
  base := b

/-- The positive roots and positive coroots are both inherited by restriction. -/
def IsKappaBase (b : (kappaRootDatum D κ).Base) : Prop :=
  ∀ i : KappaRoot D κ, (b.IsPos i ↔ D.base.IsPos i.val) ∧
    (b.flip.IsPos i ↔ D.base.flip.IsPos i.val)

/-- There is a unique base inducing the restricted positive systems. -/
def KappaBaseStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,w}) (κ : Multiplicative D.Y →* ℂˣ), ∃! b, IsKappaBase D κ b

end Langlands.Ngo
