import Langlands.Shimura.PEL.HarrisKottwitzVirtualCorrection
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples

/-! # Unpolarized rational comparison with a regular reference -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

def VirtualReferenceIntertwinerStatement
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)
    (Z : VirtualReference C P v r hAway t.rational) (Y : VirtualDatum C P v r) : Prop :=
  IsRegularRational D t.rational → t.HasMatchingAwayComponents →
  ∀ δ : D.rationalInvolution.PrimeToPoints p, IsConj t.away δ →
    (let pt := Over.mk (traitAwayPoint v).hom
     letI := GroupScheme.Tate.primeToFiniteAdeleModule Y.abelian.toGrp pt hAway
     let map := fun f : End0 Y.abelian =>
       Tate.rationalHomMap pt (fun m => m.Coprime p) f.asHom
     ∃ η : (PrimeToFiniteAdeles p ⊗[ℚ] A) ≃ₗ[PrimeToFiniteAdeles p] Tate.RationalAway Y.abelian pt p,
       (∀ a x, map (Y.action a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x)) ∧
       ∀ x, map Y.frobenius (η x) = η (x * (δ.val.1 : PrimeToFiniteAdeles p ⊗[ℚ] A))) →
    ∃ e : Rationalization.of Z.X.abelian ≅ Rationalization.of Y.abelian,
      Z.X.Intertwines Y e.hom

end Langlands.Shimura.PEL.KottwitzPointCount
