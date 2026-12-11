import Langlands.Shimura.PEL.HarrisGlobalActionLocus
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDatumWithBasis
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalActionLocus
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDeterminantComparison
import Langlands.Shimura.PEL.HarrisReflexBase

/-! # Global and prime-local compatibility of actions of the Harris order

For `p` not below `T₀`, Kottwitz's Rosati and determinant conditions on an action of the Harris
order over the `T₀`-integers of `K` (`GlobalCompatibleAction`) agree with the prime-local
conditions (`CompatibleIntegerOrderAction`) for the prime-local datum built from the integral
basis of the Harris order and the image of the `T₀`-integral determinant polynomial
(`withIntegralBasis`). -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.PrimeLocalIntegers Langlands.AbelianScheme

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open NumberField Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (secHom
  secHom_postcomp_specMap)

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
    (hOrder : Dat.order.toSubmodule =
      Submodule.span (PrimeLocalIntegers p) (D.harrisHodgePELIntegralOrder C : Set A))
    {T₀ : Finset (Global.FinitePlace K)} (hp : p ∉ primesBelow K T₀)
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T₀ : Set (Global.FinitePlace K)).integer K))
    (hf : MvPolynomial.map ((T₀ : Set (Global.FinitePlace K)).integer K).toSubring.subtype f =
      D.integralBasisReflexDeterminant C)

local notation "𝔒" => D.harrisHodgePELIntegralOrder C

/-- The prime-local datum with the order and lattice of `Dat`, the basis of its order coming
from the integral basis of the Harris order, and as determinant polynomial the image of a
`T₀`-integral form `f` of the reflex determinant of that basis. -/
def withIntegralBasis : HarrisKottwitzPrimeLocalDatum D C p :=
  Dat.withBasis (Dat.integralBasisOrderBasis hOrder)
    (MvPolynomial.map (integerToPrimeLocal K T₀ p hp) f)
    (Dat.integralBasisDeterminant_map hOrder hp f hf)

/-- The integer order of `withIntegralBasis` is the Harris order. -/
theorem integerOrder_withIntegralBasis :
    (Dat.withIntegralBasis hOrder hp f hf).integerOrder = 𝔒 :=
  Dat.integerOrder_withBasis_integralBasis hOrder _ _

/-- The identification of the integer order of `withIntegralBasis` with the Harris order. -/
def integerOrderEquivHarris : (Dat.withIntegralBasis hOrder hp f hf).integerOrder ≃ₐ[ℤ] 𝔒 :=
  Subalgebra.equivOfEq _ _ (Dat.integerOrder_withIntegralBasis hOrder hp f hf)

@[simp] theorem coe_integerOrderEquivHarris
    (x : (Dat.withIntegralBasis hOrder hp f hf).integerOrder) :
    (Dat.integerOrderEquivHarris hOrder hp f hf x : A) = x := rfl

@[simp] theorem coe_integerOrderEquivHarris_symm (x : 𝔒) :
    ((Dat.integerOrderEquivHarris hOrder hp f hf).symm x : A) = x := rfl

/-- The identification with the Harris order carries the involution of the integer order to
the involution of the Harris order. -/
theorem integerOrderEquivHarris_involution
    (x : (Dat.withIntegralBasis hOrder hp f hf).integerOrder) :
    Dat.integerOrderEquivHarris hOrder hp f hf
        ((Dat.withIntegralBasis hOrder hp f hf).integerOrderInvolution x) =
      D.harrisHodgePELIntegralInvolution C (Dat.integerOrderEquivHarris hOrder hp f hf x) :=
  Subtype.ext rfl

/-- With all units equal to one, the rescaled determinant polynomial is the determinant
polynomial of the datum. -/
theorem rescaledOrderDeterminant_one (Dat : HarrisKottwitzPrimeLocalDatum D C p) :
    Dat.rescaledOrderDeterminant 1 = Dat.determinant := by
  unfold rescaledOrderDeterminant HodgeDeterminant.rescaleVariables
  simp only [Pi.one_apply, Units.val_one, map_one, one_mul, MvPolynomial.coe_eval₂Hom]
  exact MvPolynomial.eval₂_eta _

/-- **Global and prime-local compatibility agree.** For a scheme `S` over `𝒪_K ⊗ ℤ_(p)`, an
abelian scheme `B` over `S` with a homomorphism `lam` to its dual and an action `α` of the Harris
order, Kottwitz's two conditions over the `T₀`-integers of `K` (via `integerToPrimeLocal`) hold
exactly when the prime-local conditions of `withIntegralBasis` hold for the action of its
integer order obtained through `integerOrderEquivHarris`. -/
theorem compatibleIntegerOrderAction_withIntegralBasis_iff {S : Scheme.{0}}
    (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    {B : AbelianScheme S} (P : Prerequisites.{0}) (W : DualWitness B) (lam : B ⟶ W.dual P)
    (α : D.harrisHodgePELIntegralOrder C →+* CategoryTheory.End B) :
    (Dat.withIntegralBasis hOrder hp f hf).CompatibleIntegerOrderAction s P W lam
        (α.comp (Dat.integerOrderEquivHarris hOrder hp f hf).toRingEquiv.toRingHom) ↔
      D.GlobalCompatibleAction C f
        (s ≫ Spec.map (CommRingCat.ofHom (integerToPrimeLocal K T₀ p hp))) P W lam α := by
  let e := Dat.integerOrderEquivHarris hOrder hp f hf
  let Dat' := Dat.withIntegralBasis hOrder hp f hf
  unfold CompatibleIntegerOrderAction GlobalCompatibleAction
  rw [rosatiCompatible_localizedIntegerOrderAction_iff]
  apply and_congr
  · constructor
    · intro h x
      simpa [e, integerOrderEquivHarris_involution] using h (e.symm x)
    · intro h x
      simpa [e, integerOrderEquivHarris_involution] using h (e x)
  · have hbasis (k : D.IntegralBasisIndex C) :
        homToHomP p (α (D.harrisHodgePELIntegralBasis C k)).asHom =
          ((1 : Fin Dat'.rank → (PrimeLocalIntegers p)ˣ) k : PrimeLocalIntegers p) •
            (Dat'.localizedIntegerOrderAction B
              (α.comp e.toRingEquiv.toRingHom) (Dat'.basis k)).asHom := by
      have hk : Dat'.basis k =
          Dat'.integerOrderInclusion (e.symm (D.harrisHodgePELIntegralBasis C k)) :=
        Subtype.ext (Dat.coe_integralBasisOrderBasis hOrder k)
      rw [hk, localizedIntegerOrderAction_apply_inclusion, Pi.one_apply, Units.val_one,
        one_smul, endToEndP_apply]
      exact congrArg (fun x => homToHomP p (α x).asHom)
        ((Dat.integerOrderEquivHarris hOrder hp f hf).apply_symm_apply _).symm
    have hq (V : S.Opens) :
        MvPolynomial.map (Scheme.Modules.restrictScalar V)
            (MvPolynomial.map (secHom s ⊤).hom (Dat'.rescaledOrderDeterminant 1)) =
          MvPolynomial.map (S.presheaf.map (homOfLE (le_top (a := V))).op).hom
            (MvPolynomial.map (secHom (s ≫ Spec.map
              (CommRingCat.ofHom (integerToPrimeLocal K T₀ p hp))) ⊤).hom f) := by
      rw [rescaledOrderDeterminant_one, secHom_postcomp_specMap]
      change MvPolynomial.map _ (MvPolynomial.map _
        (MvPolynomial.map (integerToPrimeLocal K T₀ p hp) f)) = _
      simp only [MvPolynomial.map_map]
      rfl
    rw [Dat'.determinantCondition_iff_rescaledOrderDeterminant s B α
      (fun k => D.harrisHodgePELIntegralBasis C k) 1 _ hbasis]
    unfold LieDeterminantCondition
    simp only [hq]
    exact Iff.rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
