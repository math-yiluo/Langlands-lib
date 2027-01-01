import Langlands.Endoscopy.LieGlobal.ConjugateDescent
import Langlands.Endoscopy.LieGlobal.LieOrbital

/-! # Rational orbital terms within an adelic orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u

/-- Translation by a norm-one adelic conjugator identifies the quotients by
rational stabilizers and preserves the contribution of the rational class. -/
def AdelicOrbitStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {n : ℕ} (c : Lie.FiniteCoordinates G n) {X Y : Additive (lieKernel G k)},
    HasToralCentralizer X → HasToralCentralizer Y →
    ∀ g : normOneSubgroup k G,
    adjoint G (Adeles k) g.val (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) X) =
      lieKernelMapLinear G (Algebra.ofId k (Adeles k)) Y →
    (∀ a : normOneSubgroup k G, a ∈ principalLieStabilizer X ↔
      g * a * g⁻¹ ∈ principalLieStabilizer Y) ∧
    (∃ e : LeftCosetSpace (principalLieStabilizer X) ≃ᵐ LeftCosetSpace (principalLieStabilizer Y),
      MeasurePreserving e (lieOrbitMeasure X) (lieOrbitMeasure Y) ∧
      ∀ x, e (LeftCosetSpace.mk _ x) = LeftCosetSpace.mk _ (g * x)) ∧
    ∀ (M : LieOrbitalMeasures X) (N : LieOrbitalMeasures Y)
      (f : Additive (lieKernel G (Adeles k)) → ℂ), IsLieSchwartz c f →
      Integrable (fun q => conjugateValue q.out.val⁻¹ f X) (lieOrbitMeasure X) →
      Integrable (fun q => conjugateValue q.out.val⁻¹ f Y) (lieOrbitMeasure Y) ∧
      M.term f = N.term f

end Langlands.Endoscopy.LieGlobal
