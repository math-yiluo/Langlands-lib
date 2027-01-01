import Langlands.Stabilization.Local.WeightedPadic.PrimitiveSplitting
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveSeries
import Langlands.Representation.CuspidalSupport.LeviInductionEndEmbedding
import Langlands.Representation.Induction.IrreducibilityReflection
import Langlands.Representation.Filtration.HomBounds
import Langlands.Representation.Smooth.IntertwinerFiniteness
import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Descent of direct summands through normalized induction -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic SmoothRep
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
section General
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {I : SmoothRep.{0,0,u} ℂ H ⥤ SmoothRep.{0,0,u} ℂ G}
  {R A B : SmoothRep.{0,0,u} ℂ H} {D : SmoothRep.{0,0,u} ℂ G}

/-- Every endomorphism of the image of `R` is obtained by applying `I`. -/
def FullAt (I : SmoothRep.{0,0,u} ℂ H ⥤ SmoothRep.{0,0,u} ℂ G)
    (R : SmoothRep.{0,0,u} ℂ H) : Prop :=
  Function.Surjective (I.map : (R ⟶ R) → (I.obj R ⟶ I.obj R))

namespace FullAt

theorem lift (h : FullAt I R) (S : Summand A R) (T : Summand B R)
    (f : I.obj A ⟶ I.obj B) : ∃ g : A ⟶ B, I.map g = f := by
  obtain ⟨g,hg⟩ := h (I.map S.r ≫ f ≫ I.map T.i)
  refine ⟨S.i ≫ g ≫ T.r,?_⟩
  simp only [Functor.map_comp,hg,Category.assoc,← I.map_comp T.i T.r,T.ir]
  rw [← Category.assoc,← I.map_comp,S.ir,I.map_id,Category.id_comp,I.map_id,Category.comp_id]

theorem reflect [I.Faithful] (h : FullAt I R) (S : Summand A R) (T : Summand B R)
    (e : I.obj A ≅ I.obj B) : Nonempty (A ≅ B) := by
  obtain ⟨f,hf⟩ := h.lift S T e.hom
  obtain ⟨g,hg⟩ := h.lift T S e.inv
  exact ⟨f,g,I.map_injective (by simp [hf,hg]),I.map_injective (by simp [hf,hg])⟩

theorem descend [I.Faithful] (h : FullAt I R) (S : Summand D (I.obj R)) :
    ∃ A : SmoothRep.{0,0,u} ℂ H, Nonempty (Summand A R) ∧ Nonempty (D ≅ I.obj A) := by
  obtain ⟨p,hp⟩ := h (S.r ≫ S.i)
  have he : p ≫ p = p := by
    apply I.map_injective
    rw [Functor.map_comp,hp,Category.assoc,← Category.assoc S.i,S.ir,Category.id_comp]
  have : IsIdempotentComplete (SmoothRep.{0,0,u} ℂ H) :=
    (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).mpr (fun _ _ _ => inferInstance)
  obtain ⟨A,i,r,hir,hri⟩ := IsIdempotentComplete.idempotents_split R p he
  have e : I.map r ≫ I.map i = S.r ≫ S.i := by rw [← I.map_comp,hri,hp]
  have e' : I.map i ≫ I.map r = 𝟙 _ := by rw [← I.map_comp,hir,I.map_id]
  refine ⟨A,⟨i,r,hir⟩,⟨S.i ≫ I.map r,I.map i ≫ S.r,?_,?_⟩⟩
  · rw [Category.assoc,← Category.assoc (I.map r),e,Category.assoc,S.ir,Category.comp_id,S.ir]
  · rw [Category.assoc,← Category.assoc S.r,← e,Category.assoc,e',Category.comp_id,e']

end FullAt

private theorem onto_of_length {V W : Type u} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ V]
    (f : V →ₗ[ℂ] W) (hi : Function.Injective f)
    (hle : Module.length ℂ W ≤ Module.length ℂ V) : Function.Surjective f := by
  have hf := Module.length_ne_top_iff.mp (ne_top_of_le_ne_top Module.length_ne_top hle)
  obtain ⟨hn,ha⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hf
  apply LinearMap.range_eq_top.mp
  by_contra h
  exact (Submodule.length_lt h).not_ge (hle.trans (LinearEquiv.ofInjective f hi).length_eq.le)

theorem fullAt_of_length [I.Faithful] (hf : R.HasFiniteLength) (ha : R.IsAdmissible)
    (m : R.representation.IntertwiningMap R.representation →ₗ[ℂ]
      (I.obj R).representation.IntertwiningMap (I.obj R).representation)
    (hm : ∀ f : R ⟶ R, m (hom f) = hom (I.map f))
    (hle : HomSpace.length (I.obj R).representation (I.obj R).representation ≤
      HomSpace.length R.representation R.representation) : FullAt I R := by
  have hn := (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).1
  have := finite_intertwiningMap_of_finiteType _ _ R.isSmooth inferInstance ha
  have hi : Function.Injective m := by
    intro f g he
    have e : (ofHom f : R ⟶ R) = ofHom g := by
      apply I.map_injective
      apply hom_ext'
      rw [← hm,← hm]
      exact he
    exact congrArg hom e
  intro g
  obtain ⟨f,hf⟩ := onto_of_length m hi hle (hom g)
  exact ⟨ofHom f,hom_ext' ((hm _).symm.trans hf)⟩

end General

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X Y : SourceSpace F} (L : SourceLevi X Y)

theorem faithful_induce : (induce.{u} L).Faithful :=
  leviInductionFunctor_faithful L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.unipotent
    L.L.rational L.L.decomposition

theorem irreducible_of_induce (R : SmoothRep.{0,0,u} ℂ (rationalPoints Y.G))
    (h : ((induce L).obj R).IsIrreducible) : R.IsIrreducible := by
  let e := leviPointsEquiv L.L.incl L.L.levi L.L.parabolic L.L.rational
  exact (isIrreducible_comp_continuousMulEquiv_iff R.representation e.symm).mp
    (isIrreducible_of_normalizedInduction
      (isSemidirectDecomposition_pointImage L.L.incl L.L.levi L.L.radical
        L.L.parabolic.isClosedSubgroup L.L.unipotent L.L.decomposition)
      (isClosed_pointImage_comp L.L.incl L.L.radical L.L.parabolic.isClosedSubgroup
        L.L.unipotent.1.isClosedSubgroup) (pullback e.symm R)
      (continuous_projection_pointImage L.L.incl L.L.levi L.L.radical L.L.parabolic
        L.L.rational L.L.unipotent L.L.decomposition) h)

theorem fullAt_induce_of_length (R : SmoothRep.{0,0,u} ℂ (rationalPoints Y.G))
    (hf : R.HasFiniteLength) (ha : R.IsAdmissible)
    (hle : HomSpace.length ((induce L).obj R).representation ((induce L).obj R).representation ≤
      HomSpace.length R.representation R.representation) : FullAt (induce L) R := by
  have := faithful_induce.{u} L
  let m : R.representation.IntertwiningMap R.representation →ₗ[ℂ]
      ((induce L).obj R).representation.IntertwiningMap ((induce L).obj R).representation :=
    { toFun := fun f => hom ((induce L).map (ofHom (A := R) (B := R) f))
      map_add' := by intros; ext x; rfl
      map_smul' := by intros; ext x; rfl }
  exact fullAt_of_length hf ha m (fun _ => rfl) hle

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
