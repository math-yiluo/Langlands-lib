import Langlands.Endoscopy.Rigid.Global.TateCocycle
import Langlands.Endoscopy.Rigid.Global.TateSection

/-! # Simultaneous lifting of the two components of Tate's class

Use the explicit Shapiro cochain on every orbit to glue normalized
idèle cocycles whose images agree with a given global idèle class
cocycle on the respective decomposition groups.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open NumberField Galois ClassFieldTheory.Global
open scoped NumberField

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "C" => IdeleClassGroup (𝓞 E) E
local notation "Q" => i.level.Quot

attribute [local instance] relativeIdeleAction relativeIdeleClassAction localIdeleAction

/-- Idèle action through the fixed-field identification. -/
@[instance_reducible]
def quotientIdeleAction : MulDistribMulAction Q J :=
  MulDistribMulAction.compHom J i.galEquiv.toMonoidHom

/-- Idèle class action through the same identification. -/
@[instance_reducible]
def quotientClassAction : MulDistribMulAction Q C :=
  MulDistribMulAction.compHom C i.galEquiv.toMonoidHom

attribute [local instance] quotientIdeleAction quotientClassAction

open Classical in
/-- Choose an idèle representing each class, preserving the identity. -/
def ideleRep (z : C) : J := if z = 1 then 1 else z.out

@[simp] theorem ideleRep_one : i.ideleRep 1 = 1 := by simp [ideleRep]

theorem classMap_ideleRep (z : C) : i.classMap (i.ideleRep z) = z := by
  unfold ideleRep
  split
  · rw [map_one]
    symm
    assumption
  · exact QuotientGroup.out_eq' z

theorem classMap_smul (q : Q) (x : J) : i.classMap (q • x) = q • i.classMap x := rfl

/-- Coset representatives for a chosen lift. -/
def tateSection (v : Place F) : TateSection (i.incl ι v) :=
  TateSection.ofInjective (i.incl_injective ι v)

/-- A global cocycle and idèle cocycles projecting to its restrictions. -/
structure TatePair where
  global : RelativeIdeleCocycle F E
  atLift : ∀ v : ↥i.places, i.LocalIdeleCocycle ι v.val
  compatible : ∀ (v : ↥i.places) (d e : (i.atPlace ι v.val).Quot),
    i.classMap (atLift v (d, e)) =
      global (i.galEquiv (i.incl ι v.val d), i.galEquiv (i.incl ι v.val e))

variable {ι i}

namespace TatePair

variable (x : i.TatePair ι)

/-- Pull the global cocycle back to the finite quotient. -/
def pulled : NormalizedTwoCocycle Q C where
  toFun p := x.global (i.galEquiv p.1, i.galEquiv p.2)
  normalized := by simp only [map_one, x.global.normalized]
  cocycle q r s := by
    simp only [map_mul]
    exact x.global.cocycle (i.galEquiv q) (i.galEquiv r) (i.galEquiv s)

/-- Shapiro induction of the idèle cocycles, orbit by orbit. -/
def shapiro (q r : Q) (w : i.PlacesAbove ι) : J :=
  (i.tateSection ι w.1.val).two (x.atLift w.1) q r w.2

theorem shapiro_cocycle (q r t : Q) (w : i.PlacesAbove ι) :
    x.shapiro (q * r) t w * x.shapiro q r w =
      q • x.shapiro r t (i.shift ι q⁻¹ w) * x.shapiro q (r * t) w :=
  (i.tateSection ι w.1.val).two_cocycle (x.atLift w.1) (fun _ _ => rfl) q r t w.2

/-- Lift the cochain comparing the global and induced idèle classes. -/
def correction (q : Q) (w : i.PlacesAbove ι) : J :=
  i.ideleRep ((i.tateSection ι w.1.val).adjust x.pulled q w.2)

theorem correction_one (w : i.PlacesAbove ι) : x.correction 1 w = 1 := by
  rw [correction, TateSection.adjust_one, ideleRep_one]

theorem correction_restrict (v : ↥i.places) (d : (i.atPlace ι v.val).Quot) :
    x.correction (i.incl ι v.val d) (i.placeAt ι 1 v) = 1 := by
  simp only [correction, placeAt, one_smul, liftPlace]
  exact (congrArg i.ideleRep ((i.tateSection ι v.val).adjust_restrict x.pulled d)).trans
    i.ideleRep_one

/-- Multiply the induced cocycle by the differential of the correction. -/
def entry (q r : Q) (w : i.PlacesAbove ι) : J :=
  x.correction q w * (q • x.correction r (i.shift ι q⁻¹ w)) * x.shapiro q r w /
    x.correction (q * r) w

theorem entry_class (q r : Q) (w : i.PlacesAbove ι) :
    i.classMap (x.entry q r w) = x.pulled (q, r) := by
  obtain ⟨v, a⟩ := w
  simp only [entry, correction, shapiro, TateSection.two, shift, map_div, map_mul,
    classMap_ideleRep, classMap_smul, x.compatible]
  apply (div_eq_iff_eq_mul).mpr
  exact ((i.tateSection ι v.val).adjust_spec x.pulled q r a).symm

private theorem rearrange {A : Type*} [CommGroup A] (a b c d e f u v : A) :
    a * b * (c * d) * (u * v) * (e * f) = d * b * u * (c * e * v) * (f * a) := by
  ac_rfl

theorem entry_cocycle (q r t : Q) (w : i.PlacesAbove ι) :
    x.entry (q * r) t w * x.entry q r w =
      q • x.entry r t (i.shift ι q⁻¹ w) * x.entry q (r * t) w := by
  simp only [entry, smul_div', smul_mul', mul_smul, mul_inv_rev, shift_mul, mul_assoc q r t]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  rw [mul_mul_mul_comm _ (x.shapiro (q * r) t w) _ _, x.shapiro_cocycle]
  exact rearrange _ _ _ _ _ _ _ _

theorem entry_restrict (v : ↥i.places) (d e : (i.atPlace ι v.val).Quot) :
    x.entry (i.incl ι v.val d) (i.incl ι v.val e) (i.placeAt ι 1 v) = x.atLift v (d, e) := by
  have h : i.shift ι (i.incl ι v.val d)⁻¹ (i.placeAt ι 1 v) = i.placeAt ι 1 v := by
    rw [shift_placeAt, mul_one, ← map_inv]
    simpa only [one_mul] using placeAt_mul_incl (ι := ι) 1 v d⁻¹
  rw [entry, h, ← map_mul, correction_restrict, correction_restrict, correction_restrict,
    smul_one, one_mul, one_mul, div_one]
  simp only [shapiro, placeAt, one_smul, liftPlace]
  exact (i.tateSection ι v.val).two_restrict (x.atLift v) d e

/-- The simultaneous lift in Tate's idèle diagram. -/
def assemble : i.TateCocycle ι where
  toFun p := ⟨x.entry p.1 p.2, fun a b => (x.entry_class _ _ a).trans (x.entry_class _ _ b).symm⟩
  normalized := by
    refine Subtype.ext (funext fun w => ?_)
    change x.entry 1 1 w = 1
    simp only [entry, one_mul, correction_one, smul_one, shapiro, TateSection.two_one, div_one]
  cocycle q r t := Subtype.ext (funext (x.entry_cocycle q r t))

theorem assemble_global (b : i.PlacesAbove ι) (σ τ : Gal(E/F)) :
    x.assemble.globalComponent b (σ, τ) = x.global (σ, τ) := by
  obtain ⟨q, rfl⟩ := i.galEquiv.surjective σ
  obtain ⟨r, rfl⟩ := i.galEquiv.surjective τ
  rw [TateCocycle.globalComponent_apply _ b b]
  exact x.entry_class q r b

theorem assemble_local (v : ↥i.places) (d e : (i.atPlace ι v.val).Quot) :
    x.assemble.localComponent v (d, e) = x.atLift v (d, e) := x.entry_restrict v d e

end TatePair

end Langlands.Endoscopy.Rigid.Global.Index
