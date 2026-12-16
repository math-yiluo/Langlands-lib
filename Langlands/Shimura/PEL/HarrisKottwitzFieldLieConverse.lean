import Langlands.Shimura.PEL.HarrisKottwitzFieldLie

/-! # Detecting the Harris determinant condition over an infinite field -/

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum

/-- The determinant identities for all linear combinations of the order basis
on the field Lie space imply the sheaf determinant condition. -/
def FieldLieActionPDetConverseStatement
    {k : Type} [Field k] [Infinite k] (B : AbelianScheme (Spec (CommRingCat.of k)))
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (f : PrimeLocalRingOfIntegers K p →+* k)
    (α : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B) : Prop :=
  (∀ z : Fin Dat.rank → k,
    LinearMap.det (∑ t, z t • fieldLieActionP (baseScalars (Spec.map (CommRingCat.ofHom f))) B
      α.toRingHom (Dat.basis t)) = MvPolynomial.eval z (MvPolynomial.map f Dat.determinant)) →
  Dat.DeterminantCondition (Spec.map (CommRingCat.ofHom f)) B α

end Langlands.Shimura.PEL.KottwitzPointCount
