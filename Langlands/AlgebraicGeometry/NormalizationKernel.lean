import Langlands.AlgebraicGeometry.NormalizationUnits
import Langlands.AlgebraicGeometry.EquivariantNormalizationDefect
import Langlands.AbelianScheme.GroupScheme

/-! # The affine group of line bundles framed on the normalization -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ENat

namespace Langlands.AlgebraicGeometry

open Picard

/-- Serre's delta, computed with the additive quotient sheaf. -/
def serreDelta {k : Type u} [Field k] {Y Z : Scheme.{u}}
    (y : Y ⟶ Spec (CommRingCat.of k)) (ξ : Z ⟶ Y) : ℕ :=
  Module.finrank k (NormalizationDefectSections y ξ)

namespace NormalizationKernel

variable {B Y Z : Scheme.{u}} (y : Y ⟶ B) (ξ : Z ⟶ Y)

/-- Change of parameters on the total space of a family. -/
def change {T P : Over B} (f : T ⟶ P) : pullback y T.hom ⟶ pullback y P.hom :=
  pullback.map _ _ _ _ (𝟙 Y) f.left (𝟙 B) (by simp) (by simp)

/-- Evaluate a framed line at a point of its parameter scheme. -/
def value {T P : Over B} (L : RigidifiedLineBundle (normalizationBaseChange y ξ P.hom))
    (f : T ⟶ P) : RigidifiedLineBundle (normalizationBaseChange y ξ T.hom) :=
  (RigidifiedLineBundle.pullback (change y f) (change (ξ ≫ y) f)
    (by apply pullback.hom_ext <;> simp [change, normalizationBaseChange])).obj L

/-- A universal line on the curve with frame on its normalization. The
multiplication on the parameter scheme represents tensor product. -/
structure Representation where
  group : CommGroupScheme B
  affine : IsAffineHom group.X.hom
  finiteType : LocallyOfFiniteType group.X.hom
  universal : RigidifiedLineBundle (normalizationBaseChange y ξ group.X.hom)
  thin : ∀ (T : Over B) (L M : RigidifiedLineBundle (normalizationBaseChange y ξ T.hom)),
    Subsingleton (L ⟶ M)
  classify : ∀ (T : Over B) (L : RigidifiedLineBundle (normalizationBaseChange y ξ T.hom)),
    ∃! f : T ⟶ group.X, Nonempty (value y ξ universal f ≅ L)
  product : ∀ (T : Over B) (f g : T ⟶ group.X),
    Nonempty (value y ξ universal (f * g) ≅
      NormalizationUnits.tensor (value y ξ universal f) (value y ξ universal g))

end NormalizationKernel

/-- Ngô §5.1, p. 90. The dimension of the affine kernel of Picard pullback
is Serre's delta. -/
def NormalizationKernelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y Z : Scheme.{u})
    (y : Y ⟶ Spec (CommRingCat.of k)) (_ : StacksIsProjective y) [IsReduced Y]
    (_ : SchemeFiberGeometry.HasPureDimension Y 1) (ξ : Z ⟶ Y),
    IsCurveNormalization ξ →
    Module.Finite k (NormalizationDefectSections y ξ) ∧
    ∃ E : NormalizationKernel.Representation y ξ,
      topologicalKrullDim E.group.X.left = (serreDelta y ξ : WithBot ℕ∞)

end Langlands.AlgebraicGeometry
