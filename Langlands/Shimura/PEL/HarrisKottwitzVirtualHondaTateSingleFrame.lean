import Langlands.Shimura.PEL.HarrisKottwitzVirtualCorrection

/-! # The unpolarized away frame of the single virtual factor -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

/-- The factor on which the field is its own centralizer has twice its
dimension equal to the field degree and the regular away realization. -/
def VirtualSingleFrameStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M]
    (ρ : M →ₐ[ℚ] End0 X.abelian) (g : M)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) : Prop :=
  Function.Injective ρ → ρ g = X.frobenius →
  (∀ f : End0 X.abelian, f ∈ ρ.range ↔ ∀ a, Commute (ρ a) f) →
  let T := Over.mk (traitAwayPoint v).hom
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp T hAway
  (∃ d : ℕ, X.abelian.HasRelativeDimension d ∧ 2 * d = Module.finrank ℚ M) ∧
  ∃ e : (PrimeToFiniteAdeles p ⊗[ℚ] M) ≃ₗ[PrimeToFiniteAdeles p] Tate.RationalAway X.abelian T p,
    ∀ a x, Tate.rationalHomMap T (fun n => n.Coprime p) (ρ a).asHom (e x) =
      e (((1 : PrimeToFiniteAdeles p) ⊗ₜ[ℚ] a) * x)

end Langlands.Shimura.PEL.KottwitzPointCount
