import Langlands.Ngo.Hitchin.SectionBound
import Langlands.Ngo.Hitchin.FiniteFrameQuotient
import Langlands.Ngo.Hitchin.FramedClassKernel
import Langlands.Ngo.Hitchin.FramedDescent

/-! # Quotient of the marked group by evaluations of global sections -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Langlands.Ngo.Hitchin.Framing

private theorem local_eq {B : Scheme.{u}} {T : Over B}
    {F : (Over B)ᵒᵖ ⥤ Type (u+1)} (hs : CategoryTheory.Presheaf.IsSheaf
      (Scheme.fppfTopology.over B) F) (a b : F.obj (op T))
    (h : ∀ U : Sieve T, (∀ (V : Over B) (f : V ⟶ T), F.map f.op a = F.map f.op b → U f) →
      U ∈ Scheme.fppfTopology.over B T) : a = b := by
  let U : Sieve T := {
    arrows := fun _ f => F.map f.op a = F.map f.op b
    downward_closed := by
      intro V W f hf g
      simp only [op_comp, F.map_comp, types_comp_apply, hf] }
  exact (((isSheaf_iff_isSheaf_of_type _ _).mp hs) U
    (h U (fun _ _ h' => h'))).isSeparatedFor.ext fun _ _ hf => hf

variable {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k))) {C : Over X.left}
  (J₀ : CommGroupScheme C.left) {t : Spec (.of Ω) ⟶ Spec (.of k)}
  (p : Parameter X C (Over.mk t)) (x : Over.mk t ⟶ X)
  {T V : Over (Spec (.of Ω))}

local notation "Y" => Over.mk (projection X (Over.mk t))
local notation "J" => centralizer X J₀ p
local notation "M" => markedGroup X J₀ p x
local notation "RF" => rigidifiedGroups X J₀ p x
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))

/-- Evaluate a family of sections at the mark as points of the marked group scheme. -/
def frameEvaluation (T : Over (Spec (.of Ω))) :
    (family Y T ⟶ (J).X) →* (T ⟶ (M).X) :=
  MonoidHom.mk' (fun c => (baseChangePointsEquiv (mark X x) (J).toGrp T).symm
    (familyMark X x T ≫ c)) (by
      intro a b
      rw [MonObj.comp_mul, map_mul])

theorem frameEvaluation_natural (f : V ⟶ T) (c : family Y T ⟶ (J).X) :
    frameEvaluation X J₀ p x V ((Over.pullback (Y).hom).map f ≫ c) =
      f ≫ frameEvaluation X J₀ p x T c := by
  apply (baseChangePointsEquiv (mark X x) (J).toGrp V).injective
  rw [baseChangePointsEquiv_naturality]
  simp only [frameEvaluation, MonoidHom.mk'_apply, MulEquiv.apply_symm_apply,
    ← Category.assoc, familyMark_natural]

variable [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]

theorem unitClassHom_eq_one_iff_evaluation (g : T ⟶ (M).X) :
    unitClassHom X J₀ p x T g = 1 ↔ ∃ c, frameEvaluation X J₀ p x T c = g := by
  rw [unitClassHom_eq_one]
  exact exists_congr fun _ => (MulEquiv.symm_apply_eq _).symm

/-- A smooth affine quotient of the group at the mark inducing exactly the
same equality of frames as passage to classes of framed trivial torsors. -/
structure FrameKernelQuotient where
  group : GroupScheme (Spec (.of Ω))
  q : (M).toGrp ⟶ group
  affine : IsAffineHom group.X.hom
  smooth : Smooth group.X.hom
  flat : Flat q.hom.hom.left
  surj : Surjective q.hom.hom.left
  lfp : LocallyOfFinitePresentation q.hom.hom.left
  kernel : ∀ {T : Over (Spec (.of Ω))} (g : T ⟶ (M).X),
    g ≫ q.hom.hom = 1 ↔ unitClassHom X J₀ p x T g = 1

open SectionsEmbedInFiniteEtale

theorem frameKernelQuotient_nonempty [IsAlgClosed Ω]
    (h : SectionsEmbedInFiniteEtale Y J)
    (he : ∀ T, Function.Injective (markedEvaluation X J₀ p x T)) :
    Nonempty (FrameKernelQuotient X J₀ p x) := by
  let A := evaluationImage («Y» := Y) («J» := J) («M» := (M).toGrp) (frameEvaluation X J₀ p x pt)
  have : Finite A := h.finite_evaluationImage («M» := (M).toGrp) (frameEvaluation X J₀ p x pt)
  have : Smooth (J).X.hom := centralizer_smooth X J₀ p
  have : IsAffineHom (J).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J₀.X.hom p.left ‹IsAffineHom J₀.X.hom›
  have : Smooth (M).X.hom := inferInstanceAs (Smooth (Limits.pullback.snd (J).X.hom (mark X x)))
  have : IsAffineHom (M).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) (J).X.hom (mark X x) ‹IsAffineHom (J).X.hom›
  obtain ⟨Q, q, ha, hs, hq⟩ := finiteQuotient («M» := (M).toGrp) A
  refine ⟨⟨Q, q, ha, hs, hq.1, hq.2.1, hq.2.2.1, ?_⟩⟩
  intro T g
  constructor
  · rw [← mem_range_kernelι_iff, hq.2.2.2, SubgroupFunctor.mem_range]
    rintro ⟨z, rfl⟩
    apply local_eq (rigidifiedClasses_isSheaf X J₀ p x he)
    intro U hu
    apply cover_finiteInclusion A z U
    intro V f a hf
    apply hu
    change (RF).map f.op (unitClassHom X J₀ p x T _) = (RF).map f.op 1
    rw [unitClassHom_natural, map_one, hf, unitClassHom_eq_one_iff_evaluation]
    obtain ⟨c, hc⟩ := a.property
    exact ⟨_, (frameEvaluation_natural X J₀ p x (Over.homMk V.hom : V ⟶ pt) c).trans
      (congrArg ((Over.homMk V.hom : V ⟶ pt) ≫ ·) hc)⟩
  rw [unitClassHom_eq_one_iff_evaluation]
  rintro ⟨c, rfl⟩
  suffices ULift.up.{u+1} (frameEvaluation X J₀ p x T c ≫ q.hom.hom) =
      ULift.up (1 : T ⟶ Q.X) from congrArg ULift.down this
  apply local_eq (((schemeSheaf _).obj Q.X).property)
  intro U hu
  apply h.locallyConstant T c U
  intro V f d hd
  apply hu
  apply congrArg ULift.up
  change f ≫ frameEvaluation X J₀ p x T c ≫ q.hom.hom = f ≫ (1 : T ⟶ Q.X)
  let a : A := ⟨frameEvaluation X J₀ p x pt d, d, rfl⟩
  rw [MonObj.comp_one, ← Category.assoc, ← frameEvaluation_natural, hd, frameEvaluation_natural,
    ← mem_range_kernelι_iff, hq.2.2.2, SubgroupFunctor.mem_range]
  exact ⟨_, finiteInclusion_point A V a⟩

end Langlands.Ngo.Hitchin.Framing
