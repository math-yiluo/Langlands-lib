import Langlands.AbelianScheme.ArtinianDeRhamAdditivity
import Langlands.AbelianScheme.Rational
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars

/-! # Corrected de Rham pullback of rational abelian homomorphisms -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 330000

namespace Langlands.AbelianScheme

section Scalars

variable {R : Type u} [CommRing R] [Algebra ℚ R] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsSeparated f]
  (U : Scheme.AffineOpenCover.{u} X) [Finite U.I₀]

/-- Rational scalars on the degree-one de Rham module are restricted from its base ring. -/
scoped instance deRhamH1_ratModule : Module ℚ (H1 f U) := Module.restrictScalars ℚ R _

scoped instance deRhamH1_ratScalarTower : IsScalarTower ℚ R (H1 f U) :=
  IsScalarTower.restrictScalars ℚ R _

end Scalars

section Pullback

variable {R : Type u} [CommRing R] [Algebra ℚ R] [IsLocalRing R] [IsArtinianRing R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B C : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

local notation "A₀" => quotientBaseChange I A
local notation "B₀" => quotientBaseChange I B
local notation "C₀" => quotientBaseChange I C

private def integralPullback : (A₀ ⟶ B₀) →ₗ[ℤ] (H1 B.X.hom V →ₗ[R] H1 A.X.hom U) :=
  AddMonoidHom.toIntLinearMap
    { toFun := deRhamPullbackH1 hI U V
      map_zero' := deRhamPullbackH1_zero hI U V
      map_add' := deRhamPullbackH1_add hI V U }

/-- The corrected pullback extended from integral to rational homomorphisms. -/
def deRhamRationalPullback : Hom0 A₀ B₀ →ₗ[ℚ] (H1 B.X.hom V →ₗ[R] H1 A.X.hom U) :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (integralPullback hI U V))

@[simp]
theorem deRhamRationalPullback_tmul (q : ℚ) (f : A₀ ⟶ B₀) :
    deRhamRationalPullback hI U V (q ⊗ₜ[ℤ] f) = q • deRhamPullbackH1 hI U V f := rfl

@[simp]
theorem deRhamRationalPullback_ofHom (f : A₀ ⟶ B₀) :
    deRhamRationalPullback hI U V (homToHom0 f) = deRhamPullbackH1 hI U V f := by
  rw [homToHom0_apply, deRhamRationalPullback_tmul, one_smul]

@[simp]
theorem deRhamRationalPullback_id :
    deRhamRationalPullback hI U U (id0 A₀) = LinearMap.id := by
  rw [← homToHom0_id, deRhamRationalPullback_ofHom, deRhamPullbackH1_id]

variable (W : Scheme.AffineOpenCover.{u} C.X.left) [Finite W.I₀]

/-- The rational extension remains contravariantly functorial. -/
theorem deRhamRationalPullback_comp (f : Hom0 A₀ B₀) (g : Hom0 B₀ C₀) :
    deRhamRationalPullback hI U W (comp0 A₀ B₀ C₀ f g) =
      (deRhamRationalPullback hI U V f).comp (deRhamRationalPullback hI V W g) := by
  induction f using TensorProduct.inductionOn with
  | add f f' hf hf' =>
    simp only [map_add, LinearMap.add_apply, LinearMap.add_comp, hf, hf']
  | tmul q f =>
    induction g using TensorProduct.inductionOn with
    | add g g' hg hg' => simp only [map_add, LinearMap.comp_add, hg, hg']
    | tmul r g =>
      simp only [comp0_tmul, deRhamRationalPullback_tmul, deRhamPullbackH1_comp hI U V f W g,
        LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm q r]

/-- The rational endomorphisms of the actual reduced abelian scheme act
contravariantly on the degree-one de Rham module. -/
def deRhamRationalEnd : (End0 A₀)ᵐᵒᵖ →ₐ[ℚ] Module.End R (H1 A.X.hom U) where
  toFun f := deRhamRationalPullback hI U U f.unop.asHom
  map_zero' := (deRhamRationalPullback hI U U).map_zero
  map_one' := deRhamRationalPullback_id hI U
  map_add' f g := (deRhamRationalPullback hI U U).map_add f.unop.asHom g.unop.asHom
  map_mul' f g := deRhamRationalPullback_comp hI U U U f.unop.asHom g.unop.asHom
  commutes' q := by
    change deRhamRationalPullback hI U U (algebraMap ℚ (End0 A₀) q).asHom = _
    rw [end0_algebraMap, deRhamRationalPullback_tmul, deRhamPullbackH1_id]
    rfl

@[simp]
theorem deRhamRationalEnd_ofEnd (f : CategoryTheory.End A₀) :
    deRhamRationalEnd hI U (MulOpposite.op (endToEnd0 A₀ f)) =
      deRhamPullbackH1 hI U U f.asHom := deRhamRationalPullback_ofHom hI U U _

end Pullback

end Langlands.AbelianScheme
