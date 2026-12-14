import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! Norm conjugacy over fields splitting the extended CM algebra. -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator

/-- Over a field splitting the CM algebra after cyclic extension, a stable
norm of a regular rational parameter is conjugate to its diagonal image. -/
def SimilitudeSplitNormConjugacy : Prop :=
  ∀ (F : Type) [Field F] [Algebra k F], Nonempty (M →ₐ[k] L ⊗[k] F) →
  ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    let A := CommAlgCat.of k F
    let x := (G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k F)) g
    ∀ y : (H).affinePoints A, IsSimilitudeStableNorm j τ l x y →
      ∃ c : (H).affinePoints A, c⁻¹ * (G).affinePointsTarget j A x * c =
        similitudeOrderedNorm ((H).affinePointsTarget (τ).asIso.hom A) l y

end Langlands.BaseChange.Unitary
