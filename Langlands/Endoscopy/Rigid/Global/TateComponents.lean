import Langlands.Endoscopy.Rigid.Global.TateAssembly

/-! # Lifting compatible cohomology classes in Tate's idèle diagram

Kaletha, *Global rigid inner forms*, §3.1. To apply the simultaneous
lift of cocycles it suffices to have compatibility in second cohomology.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open NumberField Galois ClassFieldTheory.Global
open scoped NumberField

universe u

section Correction

variable {D A B : Type u} [Group D] [CommGroup A] [CommGroup B]
    [MulDistribMulAction D A] [MulDistribMulAction D B]

private theorem cocycle_ext {c d : NormalizedTwoCocycle D A}
    (h : c.toFun = d.toFun) : c = d := by
  cases c
  cases d
  congr

private def twistBy (c : NormalizedTwoCocycle D A) (b : D → A) (hb : b 1 = 1) :
    NormalizedTwoCocycle D A where
  toFun p := b p.1 * (p.1 • b p.2) * c p / b (p.1 * p.2)
  normalized := by simp only [one_mul, hb, smul_one, c.normalized, div_one]
  cocycle g h k := by
    simp only [smul_div', smul_mul', mul_smul, mul_assoc g h k]
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff_mul_eq_mul,
      mul_mul_mul_comm _ (c (g * h, k)) _ _, c.cocycle]
    ac_rfl

private theorem change_lift (p : A →* B) (hp : Function.Surjective p)
    (he : ∀ (d : D) (a : A), p (d • a) = d • p a)
    (l : NormalizedTwoCocycle D A) (g : NormalizedTwoCocycle D B)
    (t : D → B) (ht : ∀ d e, g (d, e) * t (d * e) = t d * (d • t e) * p (l (d, e))) :
    ∃ l' : NormalizedTwoCocycle D A, l'.cohomologyClass = l.cohomologyClass ∧
      ∀ d e, p (l' (d, e)) = g (d, e) := by
  classical
  have ht1 : t 1 = 1 := by
    have h := ht 1 1
    rw [g.normalized, l.normalized, map_one, one_mul, one_mul, one_smul, mul_one] at h
    exact (mul_right_cancel (b := t 1) (by rw [one_mul]; exact h.symm))
  let b (d : D) := if d = 1 then 1 else Classical.choose (hp (t d))
  have hb (d : D) : p (b d) = t d := by
    by_cases hd : d = 1
    · simp [b, hd, ht1]
    · simpa [b, hd] using Classical.choose_spec (hp (t d))
  let l' := twistBy l b (by simp [b])
  have hc (d e : D) : l' (d, e) * b (d * e) = b d * (d • b e) * l (d, e) :=
    div_mul_cancel _ _
  refine ⟨l', NormalizedTwoCocycle.cohomologyClass_eq_of_cochain _ _ b hc, fun d e => ?_⟩
  have h := congrArg p (hc d e)
  simp only [map_mul, he, hb] at h
  exact mul_right_cancel (h.trans (ht d e).symm)

end Correction

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "C" => IdeleClassGroup (𝓞 E) E

attribute [local instance] relativeIdeleClassAction localIdeleAction

/-- Action on idèle classes restricted to the chosen decomposition group. -/
@[instance_reducible]
def localClassAction (v : Place F) : MulDistribMulAction (i.atPlace ι v).Quot C :=
  MulDistribMulAction.compHom C (i.galEquiv.toMonoidHom.comp (i.incl ι v))

attribute [local instance] localClassAction

variable {ι i}

/-- Restrict a global factor set to the chosen decomposition group. -/
def restrictGlobal (v : ↥i.places) (g : RelativeIdeleCocycle F E) :
    NormalizedTwoCocycle (i.atPlace ι v.val).Quot C where
  toFun p := g (i.galEquiv (i.incl ι v.val p.1), i.galEquiv (i.incl ι v.val p.2))
  normalized := by simp only [map_one, g.normalized]
  cocycle d e f := by
    simp only [map_mul]
    exact g.cocycle (i.galEquiv (i.incl ι v.val d)) (i.galEquiv (i.incl ι v.val e))
      (i.galEquiv (i.incl ι v.val f))

/-- Project a local idèle cocycle to idèle classes. -/
def projectLocal (v : ↥i.places) (l : i.LocalIdeleCocycle ι v.val) :
    NormalizedTwoCocycle (i.atPlace ι v.val).Quot C where
  toFun p := i.classMap (l p)
  normalized := by rw [l.normalized, map_one]
  cocycle d e f := by
    have h := congrArg i.classMap (l.cocycle d e f)
    rw [map_mul, map_mul] at h
    exact h

variable (ι i)

/-- Representatives whose compatibility holds in ordinary degree-two cohomology. -/
structure TateComponents where
  global : RelativeIdeleCocycle F E
  atLift : ∀ v : ↥i.places, i.LocalIdeleCocycle ι v.val
  compatible : ∀ v : ↥i.places, (restrictGlobal (ι := ι) (i := i) v global).cohomologyClass =
    (projectLocal (ι := ι) (i := i) v (atLift v)).cohomologyClass

namespace TateComponents

variable {ι i} (x : i.TateComponents ι)

theorem exists_local (v : ↥i.places) :
    ∃ l : i.LocalIdeleCocycle ι v.val, l.cohomologyClass = (x.atLift v).cohomologyClass ∧
      ∀ d e, i.classMap (l (d, e)) = restrictGlobal (ι := ι) v x.global (d, e) := by
  obtain ⟨t, ht⟩ := NormalizedTwoCocycle.exists_cochain_of_cohomologyClass_eq (x.compatible v)
  exact change_lift i.classMap (fun z => ⟨i.ideleRep z, i.classMap_ideleRep z⟩)
    (fun _ _ => rfl) (x.atLift v) (restrictGlobal (ι := ι) v x.global) t ht

/-- Adjust the local representatives within their classes to make the projections exact. -/
def strict : i.TatePair ι where
  global := x.global
  atLift v := Classical.choose (x.exists_local v)
  compatible v := (Classical.choose_spec (x.exists_local v)).2

/-- A lift of the compatible pair, with the given global representative. -/
def lift : i.TateCocycle ι := x.strict.assemble

theorem lift_global (b : i.PlacesAbove ι) : x.lift.globalComponent b = x.global := by
  have h : (x.lift.globalComponent b).toFun = x.global.toFun :=
    funext fun p => x.strict.assemble_global b p.1 p.2
  exact cocycle_ext h

theorem lift_local (v : ↥i.places) :
    (x.lift.localComponent v).cohomologyClass = (x.atLift v).cohomologyClass := by
  have h : (x.lift.localComponent v).toFun = (x.strict.atLift v).toFun :=
    funext fun p => x.strict.assemble_local v p.1 p.2
  rw [cocycle_ext h]
  exact (Classical.choose_spec (x.exists_local v)).1

end TateComponents

end Langlands.Endoscopy.Rigid.Global.Index
