import Langlands.Geometry.Perverse.AffineOpenHeart
import Langlands.Geometry.Perverse.AffineUpperProof
import Langlands.Geometry.Perverse.MiddleDualityProof
import Langlands.Geometry.Perverse.SeparatedDirectImageProof

/-! # Affine open t-exactness on perverse sheaves via Verdier duality -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

private lemma ge_affineShriek (hu : AffineUpperStatement.{u})
    {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar k).Prime] {X U : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [IsSeparated U.hom] (j : U ⟶ X) [IsAffineHom j.left] [LocallyOfFiniteType j.left]
    (h : PushStable ℓ j.left) (K : Db ℓ U.left) (n : ℤ) (hK : ge ℓ U.left n K) :
    ge ℓ X.left n ((boundedConstructibleLowerShriek ℓ j).obj K) := by
  apply (middleDuality k ℓ X n _).2.2.mpr
  have hd := (middleDuality k ℓ U n K).2.2.mp hK
  have hh := hu k (.inl inferInstance) ℓ Fact.out X.left U.left X.hom j.left h _ (-n) hd
  have hi := isIso_verdierExchange ℓ j K (dualizingComplex ℓ X)
  let a := ((boundedConstructibleHom ℓ U).obj (Opposite.op K)).mapIso
    (upperShriekDualizingComplexIso ℓ j).symm
  let b := (boundedConstructibleLowerStar ℓ j).mapIso a ≪≫
    @asIso _ _ _ _ (verdierExchange ℓ j K (dualizingComplex ℓ X)) hi
  exact (le ℓ X.left (-n)).prop_of_iso b hh

/-- Affine right t-exactness implies the two heart assertions for open immersions. -/
theorem affineOpenHeart_of_upper (hu : AffineUpperStatement.{u}) : AffineOpenHeartStatement.{u} := by
  intro k _ _ ℓ _ _ X U _ _ _ _ _ _ j _ _ h e K
  refine ⟨⟨hu k (.inl inferInstance) ℓ Fact.out X.left U.left X.hom j.left h K.obj 0 K.property.1,
    ge_push ℓ j.left h K.obj 0 K.property.2⟩,
    le_extendByZero ℓ j.left e X.hom K.obj 0 K.property.1, ?_⟩
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  exact (ge ℓ X.left 0).prop_of_iso
    ((boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek ℓ j).app K.obj)
    (ge_affineShriek hu ℓ j h K.obj 0 K.property.2)

/-- Direct image and extension by zero along an affine open immersion preserve the heart. -/
theorem affineOpenHeart : AffineOpenHeartStatement.{u} :=
  affineOpenHeart_of_upper affineUpper

end Langlands.Geometry.Perverse
