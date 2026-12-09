import Langlands.AbelianScheme.RelativeLieDeterminantLocus
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDeterminantComparison

/-! # The determinant locus from an actual action at a prime -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AbelianScheme Langlands.PrimeLocalIntegers
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open NumberField

variable {E K A : Type}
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
    {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (B : AbelianScheme S) {O : Type} [Ring O]
    (a : O →+* CategoryTheory.End B)
    (b : Fin Dat.rank → O) (units : Fin Dat.rank → (PrimeLocalIntegers p)ˣ)

variable (i : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B)
    (h : ∀ k, homToHomP p (a (b k)).asHom =
      (units k : PrimeLocalIntegers p) • (i (Dat.basis k)).asHom)

/-- The closed locus enforcing the order-basis determinant on the supplied actual action. -/
def primeLocalDeterminantLocus : Over S :=
  relativeLieDeterminantLocus B a b
    (MvPolynomial.map (secHom s ⊤).hom (Dat.rescaledOrderDeterminant units))

instance primeLocalDeterminantLocus_isClosedImmersion :
    IsClosedImmersion (Dat.primeLocalDeterminantLocus s B a b units).hom := by
  unfold primeLocalDeterminantLocus
  infer_instance

include h in
/-- On every scheme test the closed locus imposes the unchanged prime-local determinant
condition on the pulled-back localized action. -/
theorem primeLocalDeterminantLocus_nonempty_iff (T : Over S) :
    Nonempty (T ⟶ Dat.primeLocalDeterminantLocus s B a b units) ↔
      Dat.DeterminantCondition (T.hom ≫ s) ((baseChange T.hom).obj B)
        ((baseChangeEndP p T.hom B).comp i) := by
  have hT (k : Fin Dat.rank) :
      homToHomP p ((baseChangeOrderAction T.hom B a) (b k)).asHom =
        (units k : PrimeLocalIntegers p) •
          (((baseChangeEndP p T.hom B).comp i) (Dat.basis k)).asHom := by
    have hk := congrArg (baseChangeHomP p T.hom) (h k)
    rw [baseChangeHomP_homToHomP, LinearMap.map_smul] at hk
    exact hk
  have hq : MvPolynomial.map T.hom.appTop.hom
      (MvPolynomial.map (secHom s ⊤).hom (Dat.rescaledOrderDeterminant units)) =
      MvPolynomial.map (secHom (T.hom ≫ s) ⊤).hom (Dat.rescaledOrderDeterminant units) := by
    have happ : T.hom.appLE ⊤ ⊤ le_top = T.hom.appTop :=
      Scheme.Hom.appLE_eq_app T.hom (U := ⊤)
    rw [MvPolynomial.map_map, ← CommRingCat.hom_comp, ← happ, secHom_comp_appLE]
  unfold primeLocalDeterminantLocus
  rw [relativeLieDeterminantLocus_nonempty_iff, hq]
  exact (Dat.determinantCondition_iff_rescaledOrderDeterminant
    (T.hom ≫ s) ((baseChange T.hom).obj B) (baseChangeOrderAction T.hom B a) b units
    ((baseChangeEndP p T.hom B).comp i) hT).symm

#print axioms primeLocalDeterminantLocus_isClosedImmersion
#print axioms primeLocalDeterminantLocus_nonempty_iff

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
