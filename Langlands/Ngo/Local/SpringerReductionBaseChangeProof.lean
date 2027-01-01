import Langlands.Ngo.Local.SpringerReductionBaseChange
import Langlands.AlgebraicGeometry.IndSchemePresentation.BaseChangeProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.ProjectiveReductionProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.BoundedNeighborhoodsProof
import Langlands.AlgebraicGeometry.SeparableReducedBaseChange

/-! # Reduced stages of a Springer model under algebraic extension -/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.IndSchemePresentation Langlands.IndSchemePresentation.BaseChange

namespace Langlands.Ngo.Local
namespace SpringerBaseChange

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
local notation "D" => SmoothNormalizer.res (base k K)
local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Spec (CommRingCat.of K)
local notation "f₀" => baseMap k K

variable {F : CommAlgCat.{u} k ⥤ Type v} {F' : CommAlgCat.{u} K ⥤ Type v}
  (N : IndSchemePresentation (k := CommRingCat.of k) F)
  (ι : SmoothNormalizer.res (base k K) ⋙ F ≅ F')

/-- Transport the pullbacks of the individual stages through the comparison. -/
def stages : IndSchemePresentation (k := CommRingCat.of K) F' where
  X n := (Over.pullback f₀).obj (N.X n)
  step n := (Over.pullback f₀).map (N.step n)
  closed n := MorphismProperty.overPullbackMap (P := @IsClosedImmersion) _ _ (N.closed n)
  points n A y := ι.hom.app A (N.points n _ (descend (N.X n) A y))
  injective n A := (ι.app A).toEquiv.injective.comp
    ((N.injective n _).comp (descend_injective _ A))
  natural n _ _ f y := by
    rw [← NatTrans.naturality_apply, Functor.comp_map, N.natural, descend_natural]
  compatible n A y := by rw [descend_step, N.compatible]
  exhaustive A x := by
    obtain ⟨z, rfl⟩ := (ι.app A).toEquiv.surjective x
    obtain ⟨n, y, hy⟩ := N.exhaustive ((D).obj A) z
    refine ⟨n, lift _ A y, ?_⟩
    simp only [descend_lift, hy]
    rfl

/-- Forgetting the extension preserves factorization through a reduced scheme. -/
private theorem descend_factors (X : Over S) (Z : Over T) [IsReduced Z.left]
    (A : CommAlgCat.{u} K) (a : (algSpec (CommRingCat.of K)).obj (op A) ⟶ Z)
    (b : Z ⟶ (Over.pullback f₀).obj X) :
    ∃ (W : Over S) (_ : IsReduced W.left)
      (u : (algSpec (CommRingCat.of k)).obj (op ((D).obj A)) ⟶ W) (v : W ⟶ X),
      u ≫ v = descend X A (a ≫ b) := by
  let W := Over.mk (Z.hom ≫ f₀)
  let u : (algSpec (CommRingCat.of k)).obj (op ((D).obj A)) ⟶ W :=
    Over.homMk a.left (by
      change a.left ≫ Z.hom ≫ f₀ = _
      rw [← Category.assoc, Over.w]
      exact spec_res_hom A)
  let v : W ⟶ X := Over.homMk (b.left ≫ pullback.fst X.hom f₀) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f₀) (Over.w b))
  refine ⟨W, inferInstanceAs (IsReduced Z.left), u, v, ?_⟩
  apply Over.OverMorphism.ext
  exact (Category.assoc a.left b.left (pullback.fst X.hom f₀)).symm

variable [Finite k] [Algebra.IsAlgebraic k K]

private theorem reduced (X : Over S) [IsReduced X.left] [LocallyOfFiniteType X.hom] :
    IsReduced ((Over.pullback f₀).obj X).left := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact Langlands.AlgebraicGeometry.SeparableReducedBaseChange.isReduced_pullback k K X.hom

/-- To extend a reduced factorization, first factor through a reduced
projective stage so that only locally Noetherian schemes need to be extended. -/
private theorem extend_image (hn : N.Projective) (U : N.Reduction) (A : CommAlgCat.{u} K)
    (x : F.obj ((D).obj A)) (hx : N.InReduction ((D).obj A) x) :
    (stages N ι).InReduction A (ι.hom.app A x) := by
  obtain ⟨n, W, hw, a, b, rfl⟩ := hx
  obtain ⟨Z, i, _, hr, hz, hi, hs, -⟩ := (projectiveReduction N hn U).2 n
  obtain ⟨g, hg⟩ := BoundedNeighborhoods.lift_closed i b
    (fun y _ => hs.1 y)
  have := isProper_of_isProjectiveMorphism _ hz
  refine ⟨n, (Over.pullback f₀).obj Z, reduced Z, lift Z A (a ≫ g),
    (Over.pullback f₀).map i, ?_⟩
  apply congrArg (ι.hom.app A)
  apply congrArg (N.points n ((D).obj A))
  change descend (N.X n) A (lift Z A (a ≫ g) ≫ (Over.pullback f₀).map i) = a ≫ b
  rw [descend_step, descend_lift, Category.assoc, hg]

private def reduction (hn : N.Projective) (U : N.Reduction) : (stages N ι).Reduction where
  X := (Over.pullback f₀).obj U.X
  reduced := by
    have := U.reduced
    have := U.finiteType
    exact reduced U.X
  finiteType := by
    have := U.finiteType
    exact inferInstanceAs (LocallyOfFiniteType (pullback.snd U.X.hom f₀))
  points A x := ι.hom.app A (U.points ((D).obj A) (descend U.X A x))
  injective A := (ι.app A).toEquiv.injective.comp
    ((U.injective _).comp (descend_injective U.X A))
  natural f y := by
    rw [← NatTrans.naturality_apply, Functor.comp_map, U.natural, descend_natural]
  image A x := by
    constructor
    · rintro ⟨y, rfl⟩
      exact extend_image N ι hn U A _ ((U.image _ _).mp ⟨_, rfl⟩)
    · rintro ⟨n, Z, hz, a, b, rfl⟩
      obtain ⟨W, hw, u, v, huv⟩ := descend_factors (N.X n) Z A a b
      obtain ⟨y, hy⟩ := (U.image ((D).obj A) (N.points n _ (descend (N.X n) A (a ≫ b)))).mpr
        ⟨n, W, hw, u, v, congrArg (N.points n _) huv⟩
      refine ⟨lift U.X A y, ?_⟩
      simp only [descend_lift, hy]
      rfl

end
end SpringerBaseChange

open SpringerBaseChange in
set_option maxHeartbeats 1800000 in
theorem springerReductionBaseChange : SpringerReductionBaseChangeStatement.{u} := by
  intro k K _ _ _ _ _ G _ p b ε a F N hn U D ι
  refine ⟨stages N ι, reduction N ι hn U, Iso.refl _, fun n => (hn n).baseChange _,
    fun n => ⟨Iso.refl _⟩, ?_⟩
  intro A x y h
  have hy : descend U.X A x = y := Over.OverMorphism.ext h
  erw [Iso.refl_hom, Category.comp_id, ← hy]
  rfl

end Langlands.Ngo.Local
