import Langlands.Endoscopy.MW.LeviWeyl
import Langlands.Stabilization.Spectral.AdelicProperLevi

/-! # The Weyl scalar of a proper adelic Levi map -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.MW
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.InsertionScalar

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}

/-- The rational parabolic pair underlying the adelic map. -/
def pair (R : ProperLeviMap D E) : ParabolicPair G :=
  ⟨R.reductive, R.P, M, R.incl, R.levi, R.parabolic, R.rational⟩

/-- Rational normalizer cosets of the simultaneous twisted normalizer. -/
def weyl (R : ProperLeviMap D E) : Set (Set (rationalPoints G)) :=
  {s | ∃ g : rationalPoints G, (∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ G.X),
    twistedConjugate D.theta.asIso g x ∈ (pair R).leviPoints D.theta.asIso T ↔
    x ∈ (pair R).leviPoints D.theta.asIso T) ∧
    s = {h | g⁻¹ * h ∈ (SubgroupFunctor.range (R.levi ≫ R.incl)).rationalPoints}}

def scalar (R : ProperLeviMap D E) : ℂ := -(Nat.card ↥(weyl R) : ℂ)⁻¹

/-- A single scalar works for all charts of the same embedded Levi space,
including changes of parabolic and changes of origin inside the space. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} (R : ProperLeviMap D E),
    R.z ∈ (pair R).leviPoints D.theta.asIso (Over.mk (𝟙 _)) ∧
    (weyl R).Finite ∧ (weyl R).Nonempty ∧ scalar R ≠ 0 ∧
    ∀ (A : LeviSpace D.theta.asIso) (e : M ≅ A.M), e.hom ≫ A.m = R.levi ≫ R.incl →
      R.z ∈ A.leviPoints D.theta.asIso (Over.mk (𝟙 _)) →
      (∀ T, A.leviPoints D.theta.asIso T = (pair R).leviPoints D.theta.asIso T) ∧
      A.weyl A = weyl R ∧ -(Nat.card ↥(A.weyl A) : ℂ)⁻¹ = scalar R

#check pair
#check Statement

end Langlands.Stabilization.Local.InsertionScalar
