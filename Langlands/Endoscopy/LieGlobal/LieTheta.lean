import Langlands.Endoscopy.LieGlobal.Poisson
import Langlands.Global.AdelicGroupHaarMeasure

/-! # Lie algebra theta functions on the norm-one quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- The sum of the test over the rational Lie algebra conjugated by the
inverse of a representative. -/
def lieTheta (f : Additive (lieKernel G (Adeles k)) → ℂ)
    (z : NormOneRationalQuotient k G) : ℂ :=
  ∑' X, conjugateValue (z.out.val)⁻¹ f X

/-- The sum of absolute values in the same convention. -/
def lieThetaAbs (f : Additive (lieKernel G (Adeles k)) → ℂ)
    (z : NormOneRationalQuotient k G) : ℝ :=
  ∑' X, ‖conjugateValue (z.out.val)⁻¹ f X‖

/-- The two series are independent of representatives, absolutely
convergent and continuous on the actual rational quotient. -/
def LieThetaDescentStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {n : ℕ} (c : Lie.FiniteCoordinates G n)
    {f : Additive (lieKernel G (Adeles k)) → ℂ}, IsLieSchwartz c f →
    Continuous (lieTheta f) ∧ Continuous (lieThetaAbs f) ∧
    ∀ g : normOneSubgroup k G,
      let z := LeftCosetSpace.mk (rationalNormOneSubgroup k G) g
      HasSum (conjugateValue g.val⁻¹ f) (lieTheta f z) ∧
      HasSum (fun X => ‖conjugateValue g.val⁻¹ f X‖) (lieThetaAbs f z)

end Langlands.Endoscopy.LieGlobal
