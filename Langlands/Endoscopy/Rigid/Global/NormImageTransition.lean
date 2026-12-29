import Langlands.Endoscopy.Rigid.Global.NormImageQuotient
import Langlands.ClassFieldTheory.Global.CohomologyTowerProof
import Langlands.Global.AdelicFunctoriality.IdeleNormLift
import Langlands.Global.IdeleNormAbsoluteValue

/-! # Descent of norm-one representatives along a refinement

Restrict a representative from the larger relation lattice and descend it to
the smaller splitting field. The comparison in the larger field's class group
makes the resulting map continuous.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Resolution Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct

universe u

variable {F : Type u} [Field F] [NumberField F]
  {E L : IntermediateField F (AlgebraicClosure F)} [NumberField E] [NumberField L]
  [Algebra E L] [IsScalarTower F E L] [IsScalarTower E L (AlgebraicClosure F)]

namespace GeometricAdeles

/-- The maps to geometric units agree along inclusions of splitting fields. -/
theorem upIdele_inclusion (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [Algebra E L] [IsScalarTower F E L] [IsScalarTower E L (AlgebraicClosure F)]
    (x : Ideles E) : upIdele L (ideleInclusion x) = upIdele E x := by
  apply Units.ext
  let e := numberFieldAdeleTensorEquiv F E
  let l := numberFieldAdeleTensorEquiv F L
  change upTensor L (l.symm (adeleInclusion x.val)) = upTensor E (e.symm x.val)
  obtain ⟨b, hb⟩ := e.surjective x.val
  rw [← hb, AlgEquiv.symm_apply_apply]
  clear hb
  induction b using TensorProduct.inductionOn with
  | tmul a y =>
    have h : adeleInclusion (e (a ⊗ₜ[F] y)) = l (algebraMap E L a ⊗ₜ[F] y) := by
      unfold e l
      rw [numberFieldAdeleTensorEquiv_tmul, numberFieldAdeleTensorEquiv_tmul,
        map_mul, adeleInclusion_trans, adeleInclusion_diagonal]
    rw [h, AlgEquiv.symm_apply_apply]
    change algebraMap L (AlgebraicClosure F) (algebraMap E L a) ⊗ₜ[F] y =
      algebraMap E (AlgebraicClosure F) a ⊗ₜ[F] y
    rw [← IsScalarTower.algebraMap_apply E L (AlgebraicClosure F)]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]

theorem upClass_inclusion (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [Algebra E L] [IsScalarTower F E L] [IsScalarTower E L (AlgebraicClosure F)]
    (x : IdeleClasses E) : upClass L (ideleClassInclusion x) = upClass E x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  exact congrArg cl (upIdele_inclusion L a)

end GeometricAdeles

namespace LevelFirst

open GeometricAdeles

private theorem norm_one_descent {K D : Type u} [Field K] [NumberField K]
    [Field D] [NumberField D] [Algebra K D] (x : Ideles K)
    (h : IdeleAbsoluteValue.full D (ideleInclusion x) = 1) :
    IdeleAbsoluteValue.full K x = 1 := by
  have hn : Module.finrank K D ≠ 0 := Module.finrank_pos.ne'
  rw [← full_ideleNorm K D, ideleNorm_ideleInclusion, map_pow] at h
  rw [← rootHom_pow hn (IdeleAbsoluteValue.full K x), h, map_one]

variable [IsGalois F E] [IsGalois F L]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

private theorem exists_descent (h : i ≤ j) (hE : E.fixingSubgroup ≤ i.level.subgroup)
    (hL : L.fixingSubgroup ≤ j.level.subgroup) (f : normImage ι j L) :
    ∃ g : normImage ι i E, (∀ x, ideleClassInclusion (g.val x) = f.val (incX ι h x)) ∧
      normC ι hE g = downC ι h (normC ι hL f) := by
  let p := restrictIdeles ι L h (normLift f)
  obtain ⟨q, hq⟩ := realizeU_surjective ι hE (realizeU ι i L p)
  have he (x : X ι i) : ideleInclusion (q.val x) = p.val x := by
    apply upIdele_injective L
    rw [upIdele_inclusion]
    exact congrArg (fun u : fixedU ι i => u.val.eval x) hq
  have hn (x : X ι i) : IdeleAbsoluteValue.full E (q.val x) = 1 := by
    apply norm_one_descent (D := L)
    rw [he]
    exact normLift_full f (incX ι h x)
  let g : normImage ι i E := ⟨fun x => ideleClassMap E (q.val x), fun x => hn x, q, rfl⟩
  refine ⟨g, fun x => ?_, ?_⟩
  · change ideleClassMap L (ideleInclusion (q.val x)) = _
    rw [he]
    exact normLift_class f (incX ι h x)
  · rw [normC_eq hE g q (fun _ => rfl)]
    change ideleC ι i E q = downC ι h (ideleC ι j L (normLift f))
    rw [downC_ideleC]
    exact congrArg (fixedC ι i) hq

/-- Descent of the restricted class map to the smaller splitting field. -/
def downNorm (h : i ≤ j) (hE : E.fixingSubgroup ≤ i.level.subgroup)
    (hL : L.fixingSubgroup ≤ j.level.subgroup) (f : normImage ι j L) : normImage ι i E :=
  (exists_descent h hE hL f).choose

theorem normC_downNorm (h : i ≤ j) (hE : E.fixingSubgroup ≤ i.level.subgroup)
    (hL : L.fixingSubgroup ≤ j.level.subgroup) (f : normImage ι j L) :
    normC ι hE (downNorm h hE hL f) = downC ι h (normC ι hL f) :=
  (exists_descent h hE hL f).choose_spec.2

theorem continuous_downNorm (ι : PlaceEmbeddings F (AlgebraicClosure F)) (h : i ≤ j)
    (hE : E.fixingSubgroup ≤ i.level.subgroup) (hL : L.fixingSubgroup ≤ j.level.subgroup) :
    Continuous (downNorm (ι := ι) h hE hL) := by
  have : T2Space (IdeleClasses L) := t2_ideleClasses L
  have : CompactSpace (normImage ι i E) := isCompact_iff_compactSpace.mp (isCompact_normImage ι hE)
  let u (g : normImage ι i E) (x : X ι i) : IdeleClasses L := ideleClassInclusion (g.val x)
  have hu : Continuous u := continuous_pi fun x =>
    (map_continuous ideleClassInclusion).comp ((continuous_apply x).comp continuous_subtype_val)
  have hi : Function.Injective u := by
    intro a b e
    apply Subtype.ext
    funext x
    apply upClass_injective E
    rw [← upClass_inclusion L, ← upClass_inclusion L (b.val x)]
    exact congrArg (upClass L) (congrFun e x)
  apply (hu.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
  have he : u ∘ downNorm (ι := ι) h hE hL = fun f x => f.val (incX ι h x) :=
    funext fun f => funext (exists_descent h hE hL f).choose_spec.1
  rw [he]
  exact continuous_pi fun x => (continuous_apply _).comp continuous_subtype_val

end LevelFirst

end Langlands.Endoscopy.Rigid.Global
