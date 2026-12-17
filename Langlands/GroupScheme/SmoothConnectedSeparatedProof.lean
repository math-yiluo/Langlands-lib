import Langlands.GroupScheme.SmoothConnectedSeparated
import Langlands.GroupScheme.RelativeIdentityComponent.QuasiCompactOfFibres
import Langlands.GroupScheme.FieldSeparatedProof
import Langlands.GroupScheme.KernelPresentation

/-! # The unit of a smooth group with geometrically connected fibres is closed -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme

open RelativeIdentityComponent FiniteEtaleImage

namespace SmoothConnectedSeparated

variable {S : Scheme.{u}} (G : GroupScheme S) {P : Over S} (i : P ⟶ G.X)

/-- Division on an open subscheme of the group. -/
private abbrev division := (fst P P ≫ i) / (snd P P ≫ i)

/-- Division takes the value one precisely on the diagonal. -/
private lemma division_square {C : Type v} [Category.{w} C] [CartesianMonoidalCategory C]
    {Y X : C} [GrpObj X] (j : Y ⟶ X) [Mono j] :
    IsPullback (lift (𝟙 Y) (𝟙 Y)) (toUnit Y) ((fst Y Y ≫ j) / (snd Y Y ≫ j)) η[X] := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ fst Y Y) ?_ ?_ ?_⟩⟩
  · rw [GrpObj.comp_div, lift_fst_assoc, lift_snd_assoc, div_self', Hom.one_def]
  · intro s
    have h : s.fst ≫ ((fst Y Y ≫ j) / (snd Y Y ≫ j)) = s.snd ≫ η[X] := s.condition
    rw [GrpObj.comp_div, toUnit_unique s.snd (toUnit _), ← Hom.one_def,
      div_eq_one, ← Category.assoc, ← Category.assoc, cancel_mono] at h
    ext
    · simp
    · simp [h]
  · intro s
    exact toUnit_unique _ _
  · intro s m h₁ _
    rw [← h₁, Category.assoc, lift_fst, Category.comp_id]

private lemma division_eq : division G i = (i ⊗ₘ i⁻¹) ≫ μ[G.X] := by
  rw [division, div_eq_mul_inv, ← GrpObj.comp_inv, Hom.mul_def]
  congr 1

variable [IsOpenImmersion i.left]

private lemma division_open [Smooth G.X.hom] : IsOpenMap (division G i).left := by
  have : IsIso ι[G.X].left := (Over.forget S).map_isIso ι[G.X]
  have hi : IsOpenImmersion (i⁻¹).left :=
    inferInstanceAs (IsOpenImmersion (i.left ≫ ι[G.X].left))
  have h : IsOpenImmersion (i ⊗ₘ i⁻¹).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance hi
      (Over.w i).symm (Over.w i⁻¹).symm
  rw [division_eq]
  exact (isOpenMap_multiplication G).comp (i ⊗ₘ i⁻¹).left.isOpenEmbedding.isOpenMap

/-- A product of two points in a symmetric neighbourhood lies in the image of division. -/
private lemma product_subset {W : Over S} (j : W ⟶ G.X)
    (h₁ : Set.range j.left ⊆ Set.range i.left)
    (h₂ : Set.range (j⁻¹).left ⊆ Set.range i.left) :
    Set.range ((j ⊗ₘ j) ≫ μ[G.X]).left ⊆ Set.range (division G i).left := by
  let a := liftOver i j h₁
  let b := liftOver i (j⁻¹) h₂
  have ha : a ≫ i = j := liftOver_fac _ _ _
  have hb : b ≫ i⁻¹ = j := by rw [GrpObj.comp_inv, show b ≫ i = j⁻¹ from liftOver_fac _ _ _, inv_inv]
  have he : (a ⊗ₘ b) ≫ division G i = (j ⊗ₘ j) ≫ μ[G.X] := by
    rw [division_eq, tensorHom_comp_tensorHom_assoc, ha, hb]
  rintro _ ⟨x, rfl⟩
  exact ⟨(a ⊗ₘ b).left x, congrArg (fun f : W ⊗ W ⟶ G.X => f.left x) he⟩

variable [Smooth G.X.hom] [GeometricallyConnected G.X.hom]

private lemma mem_range_division (x : G.X.left)
    (he : unitSection G (G.X.hom x) ∈ Set.range i.left) : x ∈ Set.range (division G i).left := by
  let U := i.left.opensRange
  let V := U ⊓ ι[G.X].left ⁻¹ᵁ U
  let W : Over S := Over.mk (V.ι ≫ G.X.hom)
  let j : W ⟶ G.X := Over.homMk V.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
  have h₁ : Set.range j.left ⊆ Set.range i.left := by rintro _ ⟨w, rfl⟩; exact w.2.1
  have h₂ : Set.range (j⁻¹).left ⊆ Set.range i.left := by rintro _ ⟨w, rfl⟩; exact w.2.2
  apply product_subset G i j h₁ h₂
  let s := G.X.hom x
  have he' : unitSection G s ∈ Set.range j.left := by
    have hv : ι[G.X].left (unitSection G s) = unitSection G s :=
      congrArg (fun f : 𝟙_ (Over S) ⟶ G.X => f.left s) (GrpObj.one_inv (G := G.X))
    exact ⟨⟨unitSection G s, he, show ι[G.X].left (unitSection G s) ∈ U from hv.symm ▸ he⟩, rfl⟩
  have : Smooth (residueFiber G s).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom (S.fromSpecResidueField s)))
  have : ConnectedSpace (residueFiber G s).X.left := inferInstanceAs (ConnectedSpace (G.X.hom.fiber s))
  have hy : G.X.hom.asFiber x ∈ IdentityComponent.identitySet (residueFiber G s) := by
    rw [IdentityComponent.identitySet, PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  exact G.X.hom.fiberι_asFiber x ▸ fiberι_mem_range_product G j s he' hy

private lemma closed_unit : IsClosed (Set.range (unitSection G)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hU, he, -⟩ := exists_isAffineOpen_mem_and_subset
    (show unitSection G (G.X.hom x) ∈ (⊤ : G.X.left.Opens) from trivial)
  let Q : Over S := Over.mk (U.ι ≫ G.X.hom)
  let j : Q ⟶ G.X := Over.homMk U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsAffine Q.left := hU
  have : IsSeparated Q.hom := inferInstance
  have : Mono j := Over.mono_of_mono_left _
  have h := (division_square j).map (Over.forget S)
  change IsPullback (pullback.diagonal Q.hom) Q.hom (division G j).left (unitSection G) at h
  let D := division G j
  let A := (Set.range (unitSection G))ᶜ
  have hopen : IsOpen (D.left ⁻¹' A) := by
    have hc := (pullback.diagonal Q.hom).isClosedEmbedding.isClosed_range
    rw [range_of_isPullback h] at hc
    exact hc.isOpen_compl
  obtain ⟨y, hy⟩ := mem_range_division G j x ⟨⟨_, he⟩, rfl⟩
  exact ⟨D.left '' (D.left ⁻¹' A), Set.image_preimage_subset _ _, division_open G j _ hopen,
    y, show D.left y ∈ A from hy.symm ▸ hx, hy⟩

end SmoothConnectedSeparated

/-- Separatedness follows by pulling back the closed unit along division on the whole group. -/
theorem smoothConnectedSeparated : SmoothConnectedSeparatedStatement.{u} := by
  intro S G hsm hconn
  have : IsImmersion η[G.X].left := unit_isImmersion G
  have he : IsClosedImmersion η[G.X].left :=
    IsClosedImmersion.of_isPreimmersion _ (SmoothConnectedSeparated.closed_unit G)
  have h := (diagonal_isPullback_unit G.X).map (Over.forget S)
  change IsPullback (pullback.diagonal G.X.hom) G.X.hom _ η[G.X].left at h
  exact ⟨MorphismProperty.of_isPullback h.flip he⟩

end Langlands.GroupScheme
