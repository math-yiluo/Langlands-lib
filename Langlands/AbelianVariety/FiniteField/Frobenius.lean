import Langlands.AbelianVariety.FiniteField.Hom
import WeilConjectures.AlgebraicGeometry.SchemeFrobenius
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Frobenius in the rational endomorphism algebra -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Langlands.AbelianVariety

variable {k : Type u} [Field k]

/-- The rational endomorphism algebra of an abelian variety over `k`. -/
abbrev End0 (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] :=
  ℚ ⊗[ℤ] CommGroupScheme.End (commGroupScheme A)

variable [Finite k]

private def frobeniusOver (X : Over (Spec (.of k))) : X ⟶ X :=
  Over.homMk (X.hom.absoluteFrobenius 1) (X.hom.absoluteFrobenius_comp 1)

private theorem frobeniusOver_naturality {X Y : Over (Spec (.of k))} (f : X ⟶ Y) :
    frobeniusOver X ≫ f = f ≫ frobeniusOver Y := by
  apply Over.OverMorphism.ext
  change X.hom.absoluteFrobenius 1 ≫ f.left = f.left ≫ Y.hom.absoluteFrobenius 1
  simpa only [Over.w] using Scheme.Hom.absoluteFrobenius_naturality f.left Y.hom 1

private instance (A : Over (Spec (.of k))) [GrpObj A] : IsMonHom (frobeniusOver A) where
  one_hom := by
    have h : frobeniusOver (𝟙_ (Over (Spec (.of k)))) = 𝟙 _ := by
      apply Over.OverMorphism.ext
      exact Scheme.Hom.absoluteFrobenius_spec 1
    rw [← frobeniusOver_naturality, h, Category.id_comp]
  mul_hom := by
    have h : frobeniusOver (A ⊗ A) = frobeniusOver A ⊗ₘ frobeniusOver A := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [tensorHom_fst, frobeniusOver_naturality]
      · rw [tensorHom_snd, frobeniusOver_naturality]
    rw [← frobeniusOver_naturality, h]

/-- The `#k`-power scheme Frobenius as an endomorphism of an abelian variety over `k`. -/
def frobenius (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] : Hom A A :=
  Additive.ofMul (Grp.ofHom (frobeniusOver A))

/-- The image of the scheme Frobenius in `End⁰(A)`. -/
def frobenius0 (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] : End0 A :=
  (1 : ℚ) ⊗ₜ[ℤ] CategoryTheory.End.of (frobenius A)

end Langlands.AbelianVariety
