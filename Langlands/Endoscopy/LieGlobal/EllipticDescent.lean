import Langlands.Endoscopy.LieGlobal.ParabolicEigenvalue
import Langlands.Endoscopy.LieGlobal.LieTheta
import Langlands.GroupScheme.Adjoint.Quotient
import Langlands.GroupScheme.Lie.AdRangeBaseChange
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.SchematicImage
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Detecting the spectral obstruction at a single extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme
open scoped GroupScheme.Lie.FieldLie

universe u

/-- The full centralizer is a torus with anisotropic image in the
adjoint quotient. The center of the ambient group may be split. -/
def HasEllipticCentralizer {K : Type u} [Field K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (x : Additive (lieKernel H K)) : Prop :=
  ∃ (C : GroupScheme (Spec (CommRingCat.of K))) (i : C ⟶ H)
    (A : GroupScheme (Spec (CommRingCat.of K))) (_ : IsAffineHom A.X.hom)
    (p : H ⟶ A) (_ : QuasiCompact (i ≫ p).hom.hom.left),
    (Lie.elementCentralizer H x.toMul).IsRepresentedBy i ∧ IsTorus C ∧
    IsAdjointQuotient p ∧ IsAnisotropic (SchematicImage.image (i ≫ p))

/-- Require the rational tangent condition only for vectors that contribute
some nonzero summand. -/
def EllipticContributions {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (f : Additive (lieKernel G (Adeles k)) → ℂ) : Prop :=
  ∀ (g : normOneSubgroup k G) (X : Additive (lieKernel G k)),
    conjugateValue g.val⁻¹ f X ≠ 0 → HasEllipticSpectrum X

/-- Support on elliptic elements after a single field projection implies
the rational spectral condition for every nonzero summand. -/
def EllipticDescentStatement : Prop :=
  ∀ {k K : Type u} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom]
    (π : Adeles k →ₐ[k] K)
    (e : Additive (lieKernel G K) ≃ₗ⁅K⁆ Additive (lieKernel H K))
    (f : Additive (lieKernel G (Adeles k)) → ℂ),
    (∀ y, f y ≠ 0 → HasEllipticCentralizer (e (lieKernelMapLinear G π y))) →
    EllipticContributions f

end Langlands.Endoscopy.LieGlobal
