import Langlands.Endoscopy.Cover.Levi.Quadratic
import Langlands.Endoscopy.EllipticSL2.SchemeProof
import Langlands.GroupScheme.Rational.LeviCentralizerCharacterizationProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Reductive.SpecialLinear
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent

/-! # Splitting over the quadratic field and the obstruction over the base -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Stabilization.Geometric (IsLeviIn)
open scoped CategoryTheory.MonObj MatrixGroups Classical

namespace Langlands.Endoscopy.Cover.QuadraticLevi
open EllipticSL2

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {F : Type u} [Field F]

/-- A maximal torus split over the ground field occurs itself as a Levi. -/
theorem isLeviOverBase_of_split_maximal
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalTorus i) (hs : IsSplitTorus S.toGrp) : IsLeviIn i := by
  apply (leviCentralizerCharacterization F G hG S.toGrp i).2
  refine ⟨S, i, 𝟙 _, ⟨hs, hi.2.1⟩,
    ⟨hi.2.1.mono_overHom, (maximalTorusCentralizer F G hG S i hi).symm⟩,
    Category.id_comp _, ⟨⟨hs, IsClosedSubgroup.of_iso (Iso.refl _)⟩, ?_⟩, ?_⟩
  · intro U x V b g
    exact mul_comm _ _
  · intro A j hj f hf
    apply hi.2.2 A (j ≫ i) f hj.1.1.isTorus (hj.1.2.comp hi.2.1)
    rw [← Category.assoc, hf, Category.id_comp]

/-- An anisotropic rational Levi already contains every rational point. -/
theorem surjective_of_anisotropic_levi
    {G M : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {i : M ⟶ G} (ha : IsAnisotropic M) (hi : IsLeviIn i) :
    Function.Surjective (rationalPoints.map i) := by
  obtain ⟨A, a, j, -, hr, -, hj⟩ := (leviCentralizerCharacterization F G hG M i).1 hi
  let := ha.subsingleton_hom_of_isSplitSubtorus hj.1.1 G
  have hzero : a = 0 := Subsingleton.elim _ _
  intro g
  have hg : g ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 _)) := by
    rw [hr.2, hzero]
    intro U f t
    change Commute (f ≫ g) (t ≫ (1 : A.X ⟶ G.X))
    rw [MonObj.comp_one]
    exact Commute.one_right _
  exact SubgroupFunctor.mem_range.mp hg

/-- The lower transvection does not belong to the multiplication torus. -/
theorem schemeEmbed_not_surjective (d : F) :
    ¬ Function.Surjective (rationalPoints.map (schemeEmbed d)) := by
  let g : SL(2,F) := ⟨!![1,0;1,1], by simp [Matrix.det_fin_two]⟩
  intro h
  obtain ⟨x, hx⟩ := h ((SpecialLinear.Root.rationalMatrixEquiv F).symm g)
  have he := rationalMatrixEquiv_schemeEmbed d x
  rw [hx, MulEquiv.apply_symm_apply] at he
  have h₁ : (0 : F) = (rationalTorusEquiv d x).val.val.im :=
    congrArg (fun a : SL(2,F) => a.val 0 1) he
  have h₂ : (1 : F) = d * (rationalTorusEquiv d x).val.val.im :=
    congrArg (fun a : SL(2,F) => a.val 1 0) he
  rw [← h₁, mul_zero] at h₂
  exact one_ne_zero h₂

/-- The norm-one torus splits over the quadratic field itself. -/
theorem split [CharZero F] (d : F) [Fact (¬ IsSquare d)] :
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (Extension d))).obj
      (schemeTorus d).toGrp) := by
  let τ := AlgHom.id F (Extension d)
  exact ⟨{σ : Extension d →ₐ[F] Extension d // σ ≠ τ}, inferInstance,
    ⟨WeilGm.normOneSeparableEmbeddingIso F (Extension d) (Extension d)
      (Normal.splits inferInstance) τ⟩⟩

theorem geometry : GeometryStatement.{u} := by
  intro K _ _ d _
  obtain ⟨hc, ha, hm, -⟩ := scheme K d
  have hG := SpecialLinear.isConnectedReductive K (Fin 2) 0
  let := hG.smooth
  let := hG.isAffineHom
  have hm' := (maximalTorusBaseChange K (Extension d) _ _ _ hm.1 hc).mp hm
  have he := isLeviOverBase_of_split_maximal
    (hG.baseChange_of_algebraicExtension (K := Extension d)) hm' (split d)
  have hn : ¬ IsLeviIn (schemeEmbed d) := fun h =>
    schemeEmbed_not_surjective d (surjective_of_anisotropic_levi hG ha h)
  exact ⟨⟨hG, hm.1.isConnectedReductive_of_fieldSplitting, hc,
    ⟨Extension d, inferInstance, inferInstance, he⟩⟩, split d, he,
    fun hs => hn (isLeviOverBase_of_split_maximal hG hm hs), hn⟩

end Langlands.Endoscopy.Cover.QuadraticLevi
