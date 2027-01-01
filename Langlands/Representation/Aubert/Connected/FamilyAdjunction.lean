import Langlands.Representation.Aubert.Connected.Parabolic
import Langlands.Representation.Aubert.Connected.FiniteAdjunction
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-! # The two pairs of adjunctions for the product of Levi categories -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u v

namespace Langlands.Aubert.General.RationalPointFamily.Connected

section
variable {J : Type*} [Finite J] {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasFiniteBiproducts C] {B : J → Type*} [∀ j, Category* (B j)]
    (I : ∀ j, B j ⥤ C) (R : ∀ j, C ⥤ B j)

/-- Send a family to the biproduct of the component images. -/
def sumFunctor : (∀ j, B j) ⥤ C where
  obj X := ⨁ fun j => (I j).obj (X j)
  map f := biproduct.map fun j => (I j).map (f j)
  map_id X := by
    apply biproduct.hom_ext
    intro j
    simp
  map_comp f g := by
    apply biproduct.hom_ext
    intro j
    simp

/-- A family of left adjoints gives a single left adjoint to the tuple of right adjoints. -/
def sumLeft (p : ∀ j, I j ⊣ R j) : sumFunctor I ⊣ Functor.pi' R :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => {
      toFun := fun f j => (p j).homEquiv (X j) Y (biproduct.ι (fun k => (I k).obj (X k)) j ≫ f)
      invFun := fun g => biproduct.desc fun j => ((p j).homEquiv (X j) Y).symm (g j)
      left_inv := fun f => by
        apply biproduct.hom_ext'
        intro j
        simp
      right_inv := fun g => by
        funext j
        simp }
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      change biproduct.desc (f := fun j => (I j).obj (X' j))
          (fun j => ((p j).homEquiv _ Y).symm (f j ≫ g j)) =
        biproduct.map (fun j => (I j).map (f j)) ≫
          biproduct.desc (fun j => ((p j).homEquiv (X j) Y).symm (g j))
      rw [biproduct.map_desc]
      exact congrArg biproduct.desc (funext fun j =>
        (p j).homEquiv_naturality_left_symm (f j) (g j))
    homEquiv_naturality_right := by
      intro X Y Y' f g
      funext j
      change (p j).homEquiv _ Y' (biproduct.ι (fun k => (I k).obj (X k)) j ≫ f ≫ g) =
        (p j).homEquiv _ Y (biproduct.ι (fun k => (I k).obj (X k)) j ≫ f) ≫ (R j).map g
      rw [← Category.assoc, Adjunction.homEquiv_naturality_right] }

/-- A family of right adjoints gives a single right adjoint to the tuple of left adjoints. -/
def sumRight (p : ∀ j, R j ⊣ I j) : Functor.pi' R ⊣ sumFunctor I :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => {
      toFun := fun f => biproduct.lift fun j => (p j).homEquiv X (Y j) (f j)
      invFun := fun g j => ((p j).homEquiv X (Y j)).symm
        (g ≫ biproduct.π (fun k => (I k).obj (Y k)) j)
      left_inv := fun f => by
        funext j
        exact (congrArg ((p j).homEquiv X (Y j)).symm
          (biproduct.lift_π (f := fun k => (I k).obj (Y k))
            (fun k => (p k).homEquiv X (Y k) (f k)) j)).trans (Equiv.symm_apply_apply _ _)
      right_inv := fun g => by
        apply biproduct.hom_ext
        intro j
        rw [biproduct.lift_π, Equiv.apply_symm_apply]
        rfl }
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      funext j
      change ((p j).homEquiv X' _).symm ((f ≫ g) ≫ biproduct.π (fun k => (I k).obj (Y k)) j) =
        (R j).map f ≫ ((p j).homEquiv X _).symm (g ≫ biproduct.π (fun k => (I k).obj (Y k)) j)
      rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm]
    homEquiv_naturality_right := by
      intro X Y Y' f g
      change biproduct.lift (f := fun j => (I j).obj (Y' j))
          (fun j => (p j).homEquiv X _ (f j ≫ g j)) =
        biproduct.lift (fun j => (p j).homEquiv X (Y j) (f j)) ≫
          biproduct.map (fun j => (I j).map (g j))
      rw [biproduct.lift_map]
      exact congrArg biproduct.lift (funext fun j =>
        (p j).homEquiv_naturality_right (f j) (g j)) }

theorem sumLeft_ι_counit (p : ∀ j, I j ⊣ R j) (X : C) (j : J) :
    biproduct.ι (fun k => (I k).obj ((R k).obj X)) j ≫ (sumLeft I R p).counit.app X =
      (p j).counit.app X := by
  change _ ≫ biproduct.desc (f := fun k => (I k).obj ((R k).obj X))
    (fun k => ((p k).homEquiv _ X).symm (𝟙 _)) = _
  rw [biproduct.ι_desc, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]

theorem sumLeft_unit (p : ∀ j, I j ⊣ R j) (Y : ∀ j, B j) (j : J) :
    (sumLeft I R p).unit.app Y j = (p j).unit.app (Y j) ≫
      (R j).map (biproduct.ι (fun k => (I k).obj (Y k)) j) := by
  change (p j).homEquiv _ _ (biproduct.ι (fun k => (I k).obj (Y k)) j ≫ 𝟙 _) = _
  rw [Category.comp_id, Adjunction.homEquiv_unit]

end

attribute [local instance] Abelian.hasFiniteBiproducts

open GroupScheme SmoothRep Twisted FaceStage
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (t : ℕ)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

/-- Second adjunction on a single Levi coordinate. -/
def second (K : Index i ν t) :
    induction.{u,v} hG i ν hi hν t K ⊣ oppositeJacquet.{u,v} hG i ν hi hν t K :=
  secondOf.{u,v} hG i ν hi hν t K (Finite.second.{u,v} hG i ν hi hν K.val)

/-- The finite sum of normalized inductions, with all association repetitions. -/
def inductionSum :
    LeviFamily.{u,v} hG i ν hi hν t ⥤ Rank.{u,v} hG i ν hi hν t := by
  letI := indexFintype hG i ν hi t
  exact sumFunctor (B := LeviRank.{u,v} hG i ν hi hν t) (induction.{u,v} hG i ν hi hν t)

/-- The tuple of Jacquet restrictions to the standard Levi charts. -/
def jacquetFamily :
    Rank.{u,v} hG i ν hi hν t ⥤ LeviFamily.{u,v} hG i ν hi hν t :=
  Functor.pi' (jacquet.{u,v} hG i ν hi hν t)

/-- Frobenius for the product. -/
def frobeniusSum :
    jacquetFamily.{u,v} hG i ν hi hν t ⊣ inductionSum.{u,v} hG i ν hi hν t := by
  letI := indexFintype hG i ν hi t
  exact sumRight (induction.{u,v} hG i ν hi hν t) (jacquet.{u,v} hG i ν hi hν t)
    (frobenius.{u,v} hG i ν hi hν t)

/-- Second adjunction on a single Levi coordinate. -/
def oppositeSecond (K : Index i ν t) :
    oppositeInduction.{u,v} hG i ν hi hν t K ⊣ jacquet.{u,v} hG i ν hi hν t K :=
  oppositeSecondOf.{u,v} hG i ν hi hν t K (Finite.oppositeSecond.{u,v} hG i ν hi hν K.val)

/-- The finite sum of normalized inductions, with all association repetitions. -/
def oppositeInductionSum :
    LeviFamily.{u,v} hG i ν hi hν t ⥤ Rank.{u,v} hG i ν hi hν t := by
  letI := indexFintype hG i ν hi t
  exact sumFunctor (B := LeviRank.{u,v} hG i ν hi hν t) (oppositeInduction.{u,v} hG i ν hi hν t)

/-- The tuple of Jacquet restrictions to the standard Levi charts. -/
def oppositeJacquetFamily :
    Rank.{u,v} hG i ν hi hν t ⥤ LeviFamily.{u,v} hG i ν hi hν t :=
  Functor.pi' (oppositeJacquet.{u,v} hG i ν hi hν t)

/-- Frobenius for the product. -/
def oppositeFrobeniusSum :
    oppositeJacquetFamily.{u,v} hG i ν hi hν t ⊣ oppositeInductionSum.{u,v} hG i ν hi hν t := by
  letI := indexFintype hG i ν hi t
  exact sumRight (oppositeInduction.{u,v} hG i ν hi hν t) (oppositeJacquet.{u,v} hG i ν hi hν t)
    (oppositeFrobenius.{u,v} hG i ν hi hν t)

/-- Second adjunction for the product. -/
def secondSum :
    inductionSum.{u,v} hG i ν hi hν t ⊣ oppositeJacquetFamily.{u,v} hG i ν hi hν t := by
  letI := indexFintype hG i ν hi t
  exact sumLeft (induction.{u,v} hG i ν hi hν t) (oppositeJacquet.{u,v} hG i ν hi hν t)
    (second.{u,v} hG i ν hi hν t)

/-- Second adjunction for the product. -/
def oppositeSecondSum :
    oppositeInductionSum.{u,v} hG i ν hi hν t ⊣ jacquetFamily.{u,v} hG i ν hi hν t := by
  letI := indexFintype hG i ν hi t
  exact sumLeft (oppositeInduction.{u,v} hG i ν hi hν t) (jacquet.{u,v} hG i ν hi hν t)
    (oppositeSecond.{u,v} hG i ν hi hν t)

instance induction_isLeftAdjoint (K : Index i ν t) :
    (induction.{u,v} hG i ν hi hν t K).IsLeftAdjoint :=
  (second.{u,v} hG i ν hi hν t K).isLeftAdjoint

instance induction_isRightAdjoint (K : Index i ν t) :
    (induction.{u,v} hG i ν hi hν t K).IsRightAdjoint :=
  (frobenius.{u,v} hG i ν hi hν t K).isRightAdjoint

instance jacquet_isLeftAdjoint (K : Index i ν t) :
    (jacquet.{u,v} hG i ν hi hν t K).IsLeftAdjoint :=
  (frobenius.{u,v} hG i ν hi hν t K).isLeftAdjoint

instance jacquet_isRightAdjoint (K : Index i ν t) :
    (jacquet.{u,v} hG i ν hi hν t K).IsRightAdjoint :=
  (oppositeSecond.{u,v} hG i ν hi hν t K).isRightAdjoint

instance oppositeInduction_isLeftAdjoint (K : Index i ν t) :
    (oppositeInduction.{u,v} hG i ν hi hν t K).IsLeftAdjoint :=
  (oppositeSecond.{u,v} hG i ν hi hν t K).isLeftAdjoint

instance oppositeInduction_isRightAdjoint (K : Index i ν t) :
    (oppositeInduction.{u,v} hG i ν hi hν t K).IsRightAdjoint :=
  (oppositeFrobenius.{u,v} hG i ν hi hν t K).isRightAdjoint

instance oppositeJacquet_isLeftAdjoint (K : Index i ν t) :
    (oppositeJacquet.{u,v} hG i ν hi hν t K).IsLeftAdjoint :=
  (oppositeFrobenius.{u,v} hG i ν hi hν t K).isLeftAdjoint

instance oppositeJacquet_isRightAdjoint (K : Index i ν t) :
    (oppositeJacquet.{u,v} hG i ν hi hν t K).IsRightAdjoint :=
  (second.{u,v} hG i ν hi hν t K).isRightAdjoint

instance inductionSum_isLeftAdjoint :
    (inductionSum.{u,v} hG i ν hi hν t).IsLeftAdjoint :=
  (secondSum.{u,v} hG i ν hi hν t).isLeftAdjoint

instance inductionSum_isRightAdjoint :
    (inductionSum.{u,v} hG i ν hi hν t).IsRightAdjoint :=
  (frobeniusSum.{u,v} hG i ν hi hν t).isRightAdjoint

instance jacquetFamily_isLeftAdjoint :
    (jacquetFamily.{u,v} hG i ν hi hν t).IsLeftAdjoint :=
  (frobeniusSum.{u,v} hG i ν hi hν t).isLeftAdjoint

instance jacquetFamily_isRightAdjoint :
    (jacquetFamily.{u,v} hG i ν hi hν t).IsRightAdjoint :=
  (oppositeSecondSum.{u,v} hG i ν hi hν t).isRightAdjoint

instance oppositeInductionSum_isLeftAdjoint :
    (oppositeInductionSum.{u,v} hG i ν hi hν t).IsLeftAdjoint :=
  (oppositeSecondSum.{u,v} hG i ν hi hν t).isLeftAdjoint

instance oppositeInductionSum_isRightAdjoint :
    (oppositeInductionSum.{u,v} hG i ν hi hν t).IsRightAdjoint :=
  (oppositeFrobeniusSum.{u,v} hG i ν hi hν t).isRightAdjoint

instance oppositeJacquetFamily_isLeftAdjoint :
    (oppositeJacquetFamily.{u,v} hG i ν hi hν t).IsLeftAdjoint :=
  (oppositeFrobeniusSum.{u,v} hG i ν hi hν t).isLeftAdjoint

instance oppositeJacquetFamily_isRightAdjoint :
    (oppositeJacquetFamily.{u,v} hG i ν hi hν t).IsRightAdjoint :=
  (secondSum.{u,v} hG i ν hi hν t).isRightAdjoint

instance Finite.induction_isLeftAdjoint (K : Finset (SimpleRoot i ν)) :
    (Finite.induction.{u,v} hG i ν hi hν K).IsLeftAdjoint :=
  (Finite.second.{u,v} hG i ν hi hν K).isLeftAdjoint

instance Finite.induction_isRightAdjoint (K : Finset (SimpleRoot i ν)) :
    (Finite.induction.{u,v} hG i ν hi hν K).IsRightAdjoint :=
  (Finite.frobenius.{u,v} hG i ν hi hν K).isRightAdjoint

instance Finite.jacquet_isLeftAdjoint (K : Finset (SimpleRoot i ν)) :
    (Finite.jacquet.{u,v} hG i ν hi hν K).IsLeftAdjoint :=
  (Finite.frobenius.{u,v} hG i ν hi hν K).isLeftAdjoint

instance Finite.jacquet_isRightAdjoint (K : Finset (SimpleRoot i ν)) :
    (Finite.jacquet.{u,v} hG i ν hi hν K).IsRightAdjoint :=
  (Finite.oppositeSecond.{u,v} hG i ν hi hν K).isRightAdjoint

instance Finite.oppositeInduction_isLeftAdjoint (K : Finset (SimpleRoot i ν)) :
    (Finite.oppositeInduction.{u,v} hG i ν hi hν K).IsLeftAdjoint :=
  (Finite.oppositeSecond.{u,v} hG i ν hi hν K).isLeftAdjoint

instance Finite.oppositeInduction_isRightAdjoint (K : Finset (SimpleRoot i ν)) :
    (Finite.oppositeInduction.{u,v} hG i ν hi hν K).IsRightAdjoint :=
  (Finite.oppositeFrobenius.{u,v} hG i ν hi hν K).isRightAdjoint

instance Finite.oppositeJacquet_isLeftAdjoint (K : Finset (SimpleRoot i ν)) :
    (Finite.oppositeJacquet.{u,v} hG i ν hi hν K).IsLeftAdjoint :=
  (Finite.oppositeFrobenius.{u,v} hG i ν hi hν K).isLeftAdjoint

instance Finite.oppositeJacquet_isRightAdjoint (K : Finset (SimpleRoot i ν)) :
    (Finite.oppositeJacquet.{u,v} hG i ν hi hν K).IsRightAdjoint :=
  (Finite.second.{u,v} hG i ν hi hν K).isRightAdjoint

end Langlands.Aubert.General.RationalPointFamily.Connected
