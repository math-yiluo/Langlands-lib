import Langlands.Galois.Local.SeparableUnramifiedCompletionFrobenius
import Langlands.GroupScheme.AffinePoints
import Langlands.GroupTheory.LangFixedOrbit
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # The Lang equation on smooth affine integral points -/

noncomputable section

universe u

open AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.GroupTheory Langlands.GroupScheme
open Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The special fibre of a group scheme over the ground integers. -/
abbrev integralSpecialFibre (G : GroupScheme (Spec (CommRingCat.of 𝒪[F]))) :
    GroupScheme (Spec (CommRingCat.of 𝓀[F])) :=
  (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (residue 𝒪[F])))).obj G

/-- Arithmetic Frobenius acts on integral points through the coefficient ring. -/
def integralPointArithmeticFrobenius (G : GroupScheme (Spec (CommRingCat.of 𝒪[F]))) :
    Monoid.End (Lie.AffinePoints G (Integers F)) :=
  Lie.affineMap G (arithmeticFrobenius F).toAlgHom

/-- Lang surjectivity on actual integral points of smooth affine groups whose special
fibre is connected. -/
def LangSurjectiveIntegralPointsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of 𝒪[F]))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace (integralSpecialFibre F G).X.left] (m : ℕ), 0 < m →
    LangSurjective (integralPointArithmeticFrobenius F G ^ m :
      Monoid.End (Lie.AffinePoints G (Integers F)))

end Langlands.BaseChange.Unitary
