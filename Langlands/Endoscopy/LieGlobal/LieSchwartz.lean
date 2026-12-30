import Langlands.Endoscopy.LieGlobal.Poisson

/-! # The adelic Schwartz space of a Lie algebra -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal GroupScheme

universe u

/-- The test space is independent of Lie coordinates, and is preserved
by the Fourier transform for every invertible rational pairing. -/
def LieSchwartzStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {n : ℕ} (c : Lie.FiniteCoordinates G n)
    {f : Additive (lieKernel G (Adeles k)) → ℂ}, IsLieSchwartz c f →
    (∀ {m : ℕ} (d : Lie.FiniteCoordinates G m), IsLieSchwartz d f) ∧
    ∀ (B : RationalGL k n) (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
      IsLieSchwartz c (lieFourier c B ψ f)

end Langlands.Endoscopy.LieGlobal
