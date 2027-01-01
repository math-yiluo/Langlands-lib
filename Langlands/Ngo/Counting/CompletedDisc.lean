import Langlands.Ngo.Local.GeometricResultant
import Langlands.Galois.FiniteField.Frobenius
import Langlands.Galois.Local.SeparableUnramifiedCompletedIntegers

/-! # Extending a chosen disc coordinate to the completed unramified field -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry ValuativeRel

namespace Langlands.Ngo.Counting
open LocalGalois.Separable.UnramifiedCompletion
universe u

/-- A power series coordinate on the base integer ring extends to the completed
maximal unramified extension, with arithmetic Frobenius acting on coefficients. -/
def CompletedDiscStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosure k K]
    (d : ↥𝒪[F] ≃+* PowerSeries k),
    let L := CompletedField F
    ∃ e : PowerSeries K ≃+* ↥𝒪[L],
      (Scheme.Spec.mapIso e.toCommRingCatIso.symm.op).hom ≫ Spec.algebraMap ↥𝒪[F] ↥𝒪[L] =
        Local.discCoefficientExtensionMap k K ≫ Spec.map (CommRingCat.ofHom d.toRingHom) ∧
      ∀ x, completedFieldArithmeticFrobenius F (algebraMap ↥𝒪[L] L (e x)) =
        algebraMap ↥𝒪[L] L (e (PowerSeries.map (Galois.FiniteField.arithmetic k K).toRingHom x))

end Langlands.Ngo.Counting
