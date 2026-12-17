import Langlands.GroupScheme.HenselianComponents
import Langlands.GroupScheme.Loop.GenericComparison
import Langlands.GroupScheme.Loop.MapGroup
import Langlands.GroupScheme.Loop.PicardFunctor

/-! # The kernel of the map from the neutral model on geometric Picard points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor IdentityComponent
open scoped HenselianComponents

section

variable {K : Type u} [Field K]
local notation "k₀" => CommRingCat.of K
local notation "A" => CommAlgCat.of (CommRingCat.of K) K

/-- The disc evaluated at its own residue field is the base trait. -/
def discOverId : discSpec A ≅ Over.mk (𝟙 (Spec (CommRingCat.of (PowerSeries K)))) := by
  refine Over.isoMk (Iso.refl _) ?_
  change 𝟙 (Spec (CommRingCat.of (PowerSeries K))) ≫ 𝟙 _ = _
  rw [Category.id_comp]
  symm
  change Spec.map _ = _
  rw [← Spec.map_id]
  congr 1

/-- Integral sections evaluated as positive loops. -/
def sectionPositive (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) :
    rationalPoints G ≃* (positive (k := k₀) G).obj A :=
  (G.points.mapIso (discOverId (K := K)).op).groupIsoToMulEquiv

/-- Restrict integral sections to the punctured disc. -/
def sectionLoop (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) :
    rationalPoints G →* (loop (k := k₀) G).obj A :=
  ((inclusion G).app A).hom.comp (sectionPositive G).toMonoidHom

/-- Change of structure group on geometric loops. -/
def targetLoop {H G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))} (i : H ⟶ G) :
    (loop (k := k₀) H).obj A →* (loop (k := k₀) G).obj A :=
  H.affinePointsTarget i ((punctured k₀).obj A)

end

/-- Send a loop to the trivial torsor framed by that loop, with the Picard
multiplication defined by contracted product. -/
def picardLoop {k : CommRingCat.{u}} (ht : TwistedTorsorStatement.{u})
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))) [IsCommMonObj G.X]
    [IsAffineHom G.X.hom] [Smooth G.X.hom] (A : CommAlgCat.{u} k) :
    (loop G).obj A →* (Picard.functorOfTwists ht G).obj A where
  toFun g := Quotient.mk _ (ofLoop G g)
  map_one' := rfl
  map_mul' g h := (Picard.loop_mul_loop ht g h).symm

/-- For the relative identity component of a smooth commutative affine model with
connected generic fibre, the map on geometric Picard points is surjective. Its
kernel is the finite component group of the closed fibre, with the embedding
characterized by lifting to the disc and restricting to the generic point. -/
def NeutralCosetsStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    (G H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [IsCommMonObj H.X] [Smooth G.X.hom] [Smooth H.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (i : H ⟶ G), IsRelativeIdentityComponent G i →
    ConnectedSpace ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G).X.left →
    let A := CommAlgCat.of (CommRingCat.of K) K
    letI : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
    let S := (baseChange (Spec.algebraMap (PowerSeries K) K)).obj G
    Finite (RationalComponentQuotient S) ∧
    Function.Surjective (reductionComponent K G) ∧
    Function.Bijective (targetLoop i) ∧
    ∃ δ : RationalComponentQuotient S →* (Picard.functorOfTwists ht H).obj A,
    ∃ p : (Picard.functorOfTwists ht H).obj A →* (Picard.functorOfTwists ht G).obj A,
      (∀ y x, targetLoop i x = sectionLoop G y →
        δ (reductionComponent K G y) = picardLoop ht H A x) ∧
      (∀ z, p z = (mapGroupOfTwists ht i).app A z) ∧
      Function.Injective δ ∧ δ.range = p.ker ∧ Function.Surjective p

end Langlands.GroupScheme.Loop
