import Langlands.Covering.KazhdanPatterson.SteinbergPushout

/-! # Field maps on the Steinberg presentation and its type A kernel -/

namespace Langlands.Covering.BrylinskiDeligne.SteinbergGroup

open scoped commutatorElement

variable {I F E : Type*} [Field F] [Field E] (D : SteinbergPresentationData I) (f : F →+* E)

private theorem fieldMap_weylWord_eq (α : I) (a : Fˣ) :
    D.weylWord (fun β t => rootGenerator D β (f t)) α a =
      weylWord D α (Units.map f.toMonoidHom a) := by
  simp only [weylWord, SteinbergPresentationData.weylWord, Units.coe_map, map_neg, map_inv₀]
  rfl

private theorem fieldMap_parameter_eq (c : SteinbergCommTerm I) (t u : F) :
    f (c.parameter t u) = c.parameter (f t) (f u) := by
  simp only [SteinbergCommTerm.parameter, map_mul, map_intCast, map_pow]

private theorem fieldMap_satisfiesSteinberg :
    D.SatisfiesSteinbergRelations (fun α t => rootGenerator D α (f t)) := by
  have h := rootGenerator_satisfiesSteinbergRelations (F := E) D
  refine ⟨?_, ?_⟩
  · intro α t u
    change rootGenerator D α (f t) * rootGenerator D α (f u) = rootGenerator D α (f (t + u))
    rw [map_add, h.1]
  have hRel := h.2
  cases hRank : D.rank
  · simp only [hRank] at hRel ⊢
    intro α a u
    have hneg : Units.map f.toMonoidHom (-a) = -Units.map f.toMonoidHom a := Units.map_neg f a
    rw [fieldMap_weylWord_eq, fieldMap_weylWord_eq, hneg, map_mul, map_neg, map_zpow₀]
    exact hRel α (Units.map f.toMonoidHom a) (f u)
  · simp only [hRank] at hRel ⊢
    intro α β hab t u
    rw [hRel α β hab (f t) (f u)]
    unfold SteinbergPresentationData.commutatorProduct
    apply congrArg List.prod
    exact List.map_congr_left fun term _ => congrArg (rootGenerator D term.root)
      (fieldMap_parameter_eq f term t u).symm

/-- A field homomorphism acts on a Steinberg generator by mapping its root parameter. -/
def fieldMap : SteinbergGroup F D →* SteinbergGroup E D :=
  evaluate D (fun α t => rootGenerator D α (f t)) (fieldMap_satisfiesSteinberg D f)

@[simp]
theorem fieldMap_rootGenerator (α : I) (t : F) :
    fieldMap D f (rootGenerator D α t) = rootGenerator D α (f t) :=
  evaluate_rootGenerator _ _ _ _ _

@[simp]
theorem fieldMap_weylWord (α : I) (a : Fˣ) :
    fieldMap D f (weylWord D α a) = weylWord D α (Units.map f.toMonoidHom a) := by
  change fieldMap D f (D.weylWord (rootGenerator D) α a) = _
  rw [D.map_weylWord]
  simp only [fieldMap_rootGenerator]
  exact fieldMap_weylWord_eq D f α a

@[simp]
theorem fieldMap_torusWord (α : I) (a : Fˣ) :
    fieldMap D f (torusWord D α a) = torusWord D α (Units.map f.toMonoidHom a) := by
  change fieldMap D f (weylWord D α a * weylWord D α (-1)) =
    weylWord D α (Units.map f.toMonoidHom a) * weylWord D α (-1)
  have hneg : Units.map f.toMonoidHom (-1 : Fˣ) = -1 := Units.map_neg_one f
  rw [map_mul, fieldMap_weylWord, fieldMap_weylWord, hneg]

@[simp]
theorem fieldMap_torusDefect (α : I) (a b : Fˣ) :
    fieldMap D f (torusDefect D α a b) =
      torusDefect D α (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) := by
  change fieldMap D f (torusWord D α a * torusWord D α b * (torusWord D α (a * b))⁻¹) = _
  simp only [map_mul, map_inv, fieldMap_torusWord]
  rfl

end Langlands.Covering.BrylinskiDeligne.SteinbergGroup

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open Matrix.SpecialLinearGroup (map)

variable {r m : ℕ} {F E : Type*} [Field F] [Field E] (f : F →+* E)

private theorem map_typeARootPoint (α : TypeARoot m) (t : F) :
    map f (typeARootPoint α t) = typeARootPoint α (f t) := by
  apply Subtype.ext
  change f.mapMatrix (Matrix.transvection α.val.1 α.val.2 t) =
    Matrix.transvection α.val.1 α.val.2 (f t)
  simp only [Matrix.transvection, map_add, map_one]
  exact congrArg (fun M => 1 + M) (Matrix.map_single _ _ _ f)

/-- The projection onto the special linear matrices commutes with field maps. -/
theorem typeASteinbergProjection_fieldMap :
    (typeASteinbergProjection r E).comp (SteinbergGroup.fieldMap (typeASteinbergData r) f) =
      (map f).comp (typeASteinbergProjection r F) := by
  apply SteinbergGroup.hom_ext
  intro α t
  simp only [MonoidHom.comp_apply, SteinbergGroup.fieldMap_rootGenerator,
    typeASteinbergProjection_rootGenerator, map_typeARootPoint]

/-- Scalar extension on the type A Steinberg kernel. -/
def typeASteinbergKernelMap : (typeASteinbergProjection r F).ker →* (typeASteinbergProjection r E).ker :=
  ((SteinbergGroup.fieldMap (typeASteinbergData r) f).comp (typeASteinbergProjection r F).ker.subtype).codRestrict
    _ (fun k => by
      apply MonoidHom.mem_ker.mpr
      change ((typeASteinbergProjection r E).comp (SteinbergGroup.fieldMap (typeASteinbergData r) f)) k = 1
      rw [typeASteinbergProjection_fieldMap, MonoidHom.comp_apply, MonoidHom.mem_ker.mp k.property, map_one])

@[simp]
theorem typeASteinbergKernelMap_torusDefect (α : TypeARoot (r + 1)) (a b : Fˣ) :
    typeASteinbergKernelMap f (typeASteinbergDefect α a b) =
      typeASteinbergDefect α (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) := by
  apply Subtype.ext
  exact SteinbergGroup.fieldMap_torusDefect _ _ _ _ _

end Langlands.KazhdanPatterson
