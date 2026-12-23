import Langlands.Endoscopy.Rigid.Global.TateRatios
import Langlands.Endoscopy.Rigid.Global.FiniteCup
import Langlands.GroupTheory.CocycleClassEquiv

/-! # The three projections of a Tate cocycle

The global, local and ratio components of the cocycle of maps of
sequences in Kaletha, *Global rigid inner forms*, §3.1, with coefficients
extended to full idèles. The ratio component feeds the finite cup product.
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

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

/-- Idèle action restricted to a decomposition group. -/
@[instance_reducible]
def localIdeleAction (v : Place F) : MulDistribMulAction (i.atPlace ι v).Quot J :=
  MulDistribMulAction.compHom J (i.galEquiv.toMonoidHom.comp (i.incl ι v))

/-- Normalized factor sets on a decomposition group with values in the idèles of `E`. -/
abbrev LocalIdeleCocycle (v : Place F) :=
  @NormalizedTwoCocycle (i.atPlace ι v).Quot J _ _ (i.localIdeleAction ι v)

/-- Normalized cocycles of the middle components of maps of Tate's sequences. -/
abbrev TateCocycle := NormalizedTwoCocycle i.level.Quot (i.TateValue ι)

/-- Ordinary degree-two cohomology of these middle components. -/
abbrev TateH2 := groupCohomology
  (NormalizedTwoCocycle.coefficientRepresentation i.level.Quot (i.TateValue ι)) 2

variable {ι i}

namespace TateValue

/-- The common class of all the idèles of a Tate value. -/
def common (b : i.PlacesAbove ι) : i.TateValue ι →* C where
  toFun x := i.classMap (x.val b)
  map_one' := map_one i.classMap
  map_mul' x y := map_mul i.classMap (x.val b) (y.val b)

theorem common_eq (x : i.TateValue ι) (a b : i.PlacesAbove ι) : common a x = common b x :=
  x.class_eq a b

theorem common_smul (q : i.level.Quot) (x : i.TateValue ι) (b : i.PlacesAbove ι) :
    common b (q • x) = i.classAct q (common b x) := by
  change i.classMap ((q • x).val b) = i.classAct q (i.classMap (x.val b))
  rw [smul_val, classMap_act, x.class_eq _ b]

theorem smul_at (v : ↥i.places) (d : (i.atPlace ι v.val).Quot) (x : i.TateValue ι) :
    (i.incl ι v.val d • x).val (i.placeAt ι 1 v) =
      i.ideleAct (i.incl ι v.val d) (x.val (i.placeAt ι 1 v)) := by
  rw [smul_val, shift_placeAt, mul_one, ← map_inv]
  have h := placeAt_mul_incl (ι := ι) 1 v d⁻¹
  rw [one_mul] at h
  rw [h]

end TateValue

namespace TateCocycle

open TateValue

/-- The common idèle class, transported to the actual relative Galois group. -/
def globalComponent (c : i.TateCocycle ι) (b : i.PlacesAbove ι) : RelativeIdeleCocycle F E where
  toFun p := TateValue.common b (c (i.galEquiv.symm p.1, i.galEquiv.symm p.2))
  normalized := by simp only [map_one, c.normalized]
  cocycle σ τ υ := by
    have h := congrArg (TateValue.common b) (c.cocycle (i.galEquiv.symm σ)
      (i.galEquiv.symm τ) (i.galEquiv.symm υ))
    simp only [map_mul, common_smul] at h ⊢
    have he (z : C) : i.classAct (i.galEquiv.symm σ) z = σ • z := by
      change relativeIdeleClassAut F E (i.galEquiv (i.galEquiv.symm σ)) z = _
      rw [MulEquiv.apply_symm_apply]
      rfl
    rw [he] at h
    exact h

theorem globalComponent_apply (c : i.TateCocycle ι) (a b : i.PlacesAbove ι)
    (q r : i.level.Quot) :
    c.globalComponent a (i.galEquiv q, i.galEquiv r) = i.classMap ((c (q, r)).val b) := by
  change TateValue.common a (c (i.galEquiv.symm (i.galEquiv q), i.galEquiv.symm (i.galEquiv r))) = _
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  exact common_eq _ a b

attribute [local instance] localIdeleAction

/-- Restrict to the decomposition group and evaluate at its chosen place. -/
def localComponent (c : i.TateCocycle ι) (v : ↥i.places) : i.LocalIdeleCocycle ι v.val where
  toFun p := (c (i.incl ι v.val p.1, i.incl ι v.val p.2)).val (i.placeAt ι 1 v)
  normalized := by simp only [map_one, c.normalized]; rfl
  cocycle d e f := by
    have h := congrArg (fun x : i.TateValue ι => x.val (i.placeAt ι 1 v))
      (c.cocycle (i.incl ι v.val d) (i.incl ι v.val e) (i.incl ι v.val f))
    simp only [Subgroup.coe_mul, Pi.mul_apply, smul_at] at h
    simp only [map_mul]
    exact h

/-- The component on the kernel of augmentation, in geometric coefficients. -/
def ratioComponent (c : i.TateCocycle ι) : i.RatioCocycle ι where
  a q r := toRatios (c (q, r))
  one r := by rw [c.one_left, map_one]
  cocycle σ q r := by
    rw [← toRatios_smul, ← map_mul, ← map_mul, c.cocycle]

/-- The finite rigid class obtained by contracting the third component with the identity. -/
def finiteClass (c : i.TateCocycle ι) (hi : i.Admissible ι) : LevelH2 ι i :=
  c.ratioComponent.finiteClass hi

theorem finiteClass_congr {c d : i.TateCocycle ι} (hi : i.Admissible ι)
    (h : c.cohomologyClass = d.cohomologyClass) : c.finiteClass hi = d.finiteClass hi := by
  obtain ⟨b, hb⟩ := NormalizedTwoCocycle.exists_cochain_of_cohomologyClass_eq h
  refine RatioCocycle.finiteClass_congr hi (fun q => toRatios (b q)) ?_
  intro σ q
  exact (show toRatios (c (i.quotient σ, q)) * toRatios (b (i.quotient σ * q)) =
      toRatios (b (i.quotient σ)) * (σ • toRatios (b q)) * toRatios (d (i.quotient σ, q)) by
    rw [← toRatios_smul, ← map_mul, ← map_mul, ← map_mul, hb])

end TateCocycle

/-- The resulting map on actual degree-two group cohomology. -/
def TateH2.finiteClass (x : i.TateH2 ι) (hi : i.Admissible ι) : LevelH2 ι i :=
  TateCocycle.finiteClass (Classical.choose (NormalizedTwoCocycle.cohomologyClass_surjective x)) hi

theorem TateCocycle.finiteClass_cohomologyClass (c : i.TateCocycle ι) (hi : i.Admissible ι) :
    TateH2.finiteClass c.cohomologyClass hi = c.finiteClass hi :=
  TateCocycle.finiteClass_congr hi
    (Classical.choose_spec (NormalizedTwoCocycle.cohomologyClass_surjective c.cohomologyClass))

end Langlands.Endoscopy.Rigid.Global.Index
