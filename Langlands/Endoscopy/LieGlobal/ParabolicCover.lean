import Langlands.Endoscopy.LieGlobal.ChamberIntegrability
import Langlands.GroupScheme.Rational.StandardParabolic

/-! # A Lie theta chamber cover from parabolic avoidance -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u

/-- A rational Lie vector contributing at a norm-one point lies outside
each standard rational parabolic obtained by omitting one simple root. -/
def AvoidsRationalParabolics {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (f : Additive (lieKernel G (Adeles k)) → ℂ) : Prop :=
  ∀ (g : normOneSubgroup k G) (X : Additive (lieKernel G k)),
    conjugateValue g.val⁻¹ f X ≠ 0 →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G),
    IsMaximalSplitTorus i → ∀ ν, IsGenericCocharacter i ν → ∀ α ∈ simpleRelativeRoots i ν,
      X.toMul.val ∉ (standardParabolic i ν (simpleRelativeRoots i ν \ {α})).carrier _

/-- The weight coordinates and multiplicities are independent of the test. -/
def ParabolicCoverStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∃ (n : ℕ) (c : Lie.FiniteCoordinates G n)
      (Δ : Type u) (_ : Fintype Δ) (m : Fin n → Δ → ℕ),
      ∀ f : Additive (lieKernel G (Adeles k)) → ℂ,
        AvoidsRationalParabolics f → HasRootChamberCover c f m

end Langlands.Endoscopy.LieGlobal
