import Langlands.ClassFieldTheory.Local.QuadraticNormBall
import Langlands.Endoscopy.LocalDuality.KappaCharacter
import Langlands.Endoscopy.LocalDuality.NormBoundary
import Langlands.Endoscopy.LocalDuality.QuadraticKappa

/-! # The local character of a quadratic norm-one torus -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalClassField
open GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The character takes the boundary of `t` to the norm sign of `t`. -/
def IsNormCharacter (F E K : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Field K] [Algebra F K] :
    letI := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) E).comm
    (NormOneH1 F E K →* ℂˣ) → Prop :=
  fun χ => ∀ (t : Fˣ) (c : NormOneH1 F E K),
    IsNormBoundary F E K t c → (χ c : ℂ) = normSign E t

/-- Evaluation of the fixed point −1 by the local cup is precisely the norm character,
including in the integral coordinate chart for either embedding of `E`. -/
def QuadraticPairingStatement : Prop :=
  ∀ (F E K : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Field K] [Algebra F K] [IsSepClosure F K] (h₂ : Module.finrank F E = 2),
    let T := WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
    letI := T.comm
    (∃! χ, IsNormCharacter F E K χ) ∧
    ∀ (τ : E →ₐ[F] K) (χ : NormOneH1 F E K →* ℂˣ),
      let L := (quadraticCoordinate F E K h₂ τ).symm.toIntLinearEquiv
      let s := quadraticKappa F E K h₂ τ
      (IsNormCharacter F E K χ ↔ IsKappaCharacter F K T L (zpowersHom ℂˣ (-1)) χ) ∧
      (IsNormCharacter F E K χ ↔ ∀ c v, χ c = v ↔ HasTorusValue F K T s c v)

end Langlands.Endoscopy.LocalDuality
