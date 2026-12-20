import Langlands.GroupScheme.Loop.SectionTangent
import Langlands.Ngo.Endoscopy.GroupTwist
import Langlands.GroupScheme.Lie.VectorActionProof

/-! # Self-centralization of the tautological Lie element on a twisted group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.Ngo
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v

namespace Langlands.GroupScheme.Loop.LieChart

variable {S : Scheme.{u}} {G : GroupScheme S} {V : Over S} [ModObj G.X V]

/-- On the double thickening, the two copies of any one tangent element commute. -/
def CommutesOnDouble (G : GroupScheme S) : Prop :=
  ∀ {T : Over S} (x : relativeKernel G T),
    Commute (infinitesimalProj (infinitesimal T) ≫ x.val)
      (infinitesimalMap (infinitesimalProj T) ≫ x.val)

/-- Independent of the particular representing Lie chart. -/
theorem selfCentralizing_iff (C : LieChart G V) : C.SelfCentralizing ↔ CommutesOnDouble G := by
  have he {T : Over S} (x : T ⟶ V) :
      (C.points T x).val • (infinitesimalProj T ≫ x) = infinitesimalProj T ≫ x ↔
      Commute (infinitesimalProj (infinitesimal T) ≫ (C.points T x).val)
        (infinitesimalMap (infinitesimalProj T) ≫ (C.points T x).val) := by
    rw [← (C.points (infinitesimal T)).injective.eq_iff, Subtype.ext_iff, C.adjoint,
      C.naturality, mul_inv_eq_iff_eq_mul, commute_iff_eq]
  constructor
  · intro h T x
    obtain ⟨y, rfl⟩ := (C.points T).surjective x
    exact (he y).mp (h y)
  · exact fun h _ x => (he x).mpr (h _)

variable {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* Aut G}
  (B : TwistedGroup ρ a)

private theorem commutes_in_frame (h : CommutesOnDouble G) {T : Over S}
    (s : ρ.F.obj (op T)) (x : relativeKernel B.bundle T) :
    Commute (infinitesimalProj (infinitesimal T) ≫ x.val)
      (infinitesimalMap (infinitesimalProj T) ≫ x.val) := by
  let t := ρ.F.map (infinitesimalProj T).op s
  obtain ⟨y, hy⟩ := (B.chart t).surjective x.val
  have hz : infinitesimalZero T ≫ y = 1 := by
    apply (B.chart (ρ.F.map (infinitesimalZero T).op t)).injective
    rw [B.naturality, hy, x.property, map_one]
  have he : ρ.F.map (infinitesimalProj (infinitesimal T)).op t =
      ρ.F.map (infinitesimalMap (infinitesimalProj T)).op t := by
    unfold t
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      infinitesimalMap_proj]
  have hm := (h ⟨y, hz⟩).map (B.chart (ρ.F.map (infinitesimalProj (infinitesimal T)).op t))
  change Commute (B.chart _ (infinitesimalProj (infinitesimal T) ≫ y))
    (B.chart _ (infinitesimalMap (infinitesimalProj T) ≫ y)) at hm
  rwa [B.naturality, he, B.naturality, hy] at hm

private theorem double_ext {T Y : Over S} (ρ : EtaleRightTorsor S D)
    (x y : infinitesimal (infinitesimal T) ⟶ Y)
    (h : ∀ {R : Over S} (g : R ⟶ T), Nonempty (ρ.F.obj (op R)) →
      infinitesimalMap (infinitesimalMap g) ≫ x = infinitesimalMap (infinitesimalMap g) ≫ y) :
    x = y := by
  let A : Sieve T :=
    { arrows := fun R _ => Nonempty (ρ.F.obj (op R))
      downward_closed := fun h i => h.map (ρ.F.map i.op) }
  have hA : A ∈ (Scheme.etaleTopology.over S) T := by
    obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback T.hom).locally_nonempty
    rw [GrothendieckTopology.mem_over_iff]
    apply (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr
    refine ⟨𝒰, ?_⟩
    rintro _ _ ⟨i⟩
    exact (Sieve.overEquiv_iff A (𝒰.f i)).mpr (h𝒰 i)
  let : Scheme.etaleTopology.{u}.Subcanonical :=
    .of_le Scheme.etaleTopology_le_proetaleTopology
  let J := Scheme.etaleTopology.over S
  have hy : Presieve.IsSheaf J (yoneda.obj Y) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have := infinitesimalFunctor_isContinuous (S := S) Scheme.etaleTopology
  have ht : Presieve.IsSheaf J ((infinitesimalFunctor S).op ⋙ yoneda.obj Y) :=
    (infinitesimalFunctor S).op_comp_isSheaf_of_types J J
      ⟨_, (isSheaf_iff_isSheaf_of_type _ _).2 hy⟩
  have hd : Presieve.IsSheaf J ((infinitesimalFunctor S).op ⋙
      (infinitesimalFunctor S).op ⋙ yoneda.obj Y) :=
    (infinitesimalFunctor S).op_comp_isSheaf_of_types J J
      ⟨_, (isSheaf_iff_isSheaf_of_type _ _).2 ht⟩
  apply (hd.isSeparated _ hA).ext
  exact fun _ g hg => h g hg

/-- The commutation identity descends through any twist in étale frames. -/
theorem CommutesOnDouble.twist (h : CommutesOnDouble G) : CommutesOnDouble B.bundle := by
  intro T x
  rw [commute_iff_eq]
  apply double_ext ρ
  rintro R g ⟨s⟩
  rw [MonObj.comp_mul, MonObj.comp_mul, infinitesimalMap_proj_assoc,
    ← infinitesimalMap_comp_assoc, infinitesimalMap_proj, infinitesimalMap_comp_assoc]
  exact (commutes_in_frame B h s (relativeKernelMap B.bundle g x)).eq

open FppfTorsor.TwistBaseChange
attribute [local instance] pulled

section Field

variable {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {f : S ⟶ Spec (CommRingCat.of k)}
  {τ : D →* Aut ((baseChange f).obj H)} (B : TwistedGroup ρ τ)

/-- A chart on a twist of an affine algebraic group has the tautological
stabilizer property on all test schemes. -/
theorem selfCentralizing_twist {W : Over S} [ModObj B.bundle.X W] (C : LieChart B.bundle W) :
    C.SelfCentralizing := by
  let : ModObj H.X (vectorScheme H) := adjointAction H
  obtain ⟨L, hL⟩ := exists_selfCentralizing (G := H) (adjointAction_act_vectorPoints H)
  intro T x
  exact C.selfCentralizing_iff.mpr (CommutesOnDouble.twist B
    ((L.pullback f).selfCentralizing_iff.mp (hL.pullback f))) x

end Field
end Langlands.GroupScheme.Loop.LieChart
