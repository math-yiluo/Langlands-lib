import Langlands.Stabilization.Elliptic.AdelicRegrouping
import Langlands.GroupScheme.Dynamic.Uniqueness
import Langlands.GroupScheme.ImageGenerationAppend

/-! # Descent of membership in a closed geometric orbit to adelic points -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic

open GroupScheme Global

/-- Suppose a closed subscheme contains the conjugates of `x` on all tests over
an algebraic closure. Every adelic point in the corresponding geometric adelic
class factors through that subscheme over the adeles themselves. -/
theorem adelicLocus_factors {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {O : Over (Spec (CommRingCat.of F))} (i : O ⟶ G.X) [IsClosedImmersion i.left]
    (x : Lie.AffinePoints G (AlgebraicClosure F))
    (h : ∀ {W : Over (Spec (CommRingCat.of F))}
      (u : W ⟶ Over.mk (algebraBaseMap F (AlgebraicClosure F))) (y : W ⟶ G.X),
      IsConj (u ≫ x) y → ∃ t : W ⟶ O, t ≫ i = y)
    (a : AdelicGroupPoints F G) (ha : a ∈ adelicLocus F G (ConjClasses.mk x)) :
    ∃ t : Over.mk (algebraBaseMap F (Adeles F)) ⟶ O, t ≫ i = a := by
  let l : Adeles F →ₐ[F] GeometricAdeles F := Algebra.TensorProduct.includeLeft
  let r : AlgebraicClosure F →ₐ[F] GeometricAdeles F := Algebra.TensorProduct.includeRight
  let p := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom l).op
  let u := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom r).op
  change ConjClasses.mk (p ≫ a) = ConjClasses.mk (u ≫ x) at ha
  obtain ⟨t, ht⟩ := h u (p ≫ a) (ConjClasses.mk_eq_mk_iff_isConj.mp ha.symm)
  have hp : IsSchemeTheoreticallyDominant p.left :=
    isSchemeTheoreticallyDominant_specMap (φ := CommRingCat.ofHom l.toRingHom)
      (Algebra.TensorProduct.includeLeft_injective (S := F) (A := Adeles F)
        (algebraMap F (AlgebraicClosure F)).injective)
  have he : t.left ≫ i.left = p.left ≫ a.left := congrArg Over.Hom.left ht
  have hk := t.left.le_ker_comp i.left
  rw [he, Scheme.Hom.ker_comp, p.left.ker_eq_bot, Scheme.IdealSheafData.map_bot] at hk
  exact ImageGeneration.exists_over_factor_of_ker_le i a hk

end Langlands.Stabilization.Elliptic
