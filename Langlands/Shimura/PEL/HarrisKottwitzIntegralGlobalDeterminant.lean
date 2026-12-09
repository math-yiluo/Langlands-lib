import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalBasisChange
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalSpreading
import Langlands.Shimura.PEL.HarrisIntegralOrderActions

/-! # The determinant polynomial of the integral Harris order over `S`-integers -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open Langlands.Global Langlands.PrimeLocalIntegers Langlands.AbelianScheme

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField

/-- Every polynomial over a number field `K` has coefficients in the `T`-integers of `K` for some
finite set `T` of finite places. -/
theorem exists_finset_integer_map_eq {K : Type} [Field K] [NumberField K] (σ : Type*)
    (g : MvPolynomial σ K) :
    ∃ (T : Finset (Global.FinitePlace K))
      (f : MvPolynomial σ ((T : Set (Global.FinitePlace K)).integer K)),
      MvPolynomial.map ((T : Set (Global.FinitePlace K)).integer K).toSubring.subtype f = g := by
  classical
  let T : Finset (Global.FinitePlace K) :=
    g.coeffs.biUnion fun c => (HeightOneSpectrum.Support.finite (R := 𝓞 K) c).toFinset
  refine ⟨T, ?_⟩
  have hsub : (g.coeffs : Set K) ⊆
      Set.range ((T : Set (Global.FinitePlace K)).integer K).toSubring.subtype := by
    intro c hc
    refine ⟨⟨c, fun v hv => ?_⟩, rfl⟩
    refine not_lt.1 fun h => hv (Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨c, Finset.mem_coe.1 hc, (Set.Finite.mem_toFinset _).2 h⟩))
  exact MvPolynomial.mem_range_map_iff_coeffs_subset.2 hsub

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀))

/-- The index type of the integral basis `harrisHodgePELIntegralBasis` of the Harris order. -/
abbrev IntegralBasisIndex : Type := Fin (Module.finrank ℤ (D.harrisHodgePELIntegralOrder C))

/-- Kottwitz's reflex determinant polynomial of the integral basis of the Harris order, with
coefficients transported to `K`. -/
def integralBasisReflexDeterminant : MvPolynomial (D.IntegralBasisIndex C) K :=
  D.kottwitzReflexDeterminantBaseChange C (isCMSection_harrisCMSection E j τ₀)
    (fun k => (D.harrisHodgePELIntegralBasis C k : A)) (D.harrisReflexToCM C).toRingHom

/-- The coefficients of the reflex determinant polynomial of the integral basis are
`T`-integers for some finite set `T` of finite places of `K`. -/
theorem exists_integer_integralBasisReflexDeterminant :
    ∃ (T : Finset (Global.FinitePlace K))
      (f : MvPolynomial (D.IntegralBasisIndex C) ((T : Set (Global.FinitePlace K)).integer K)),
      MvPolynomial.map ((T : Set (Global.FinitePlace K)).integer K).toSubring.subtype f =
        D.integralBasisReflexDeterminant C :=
  exists_finset_integer_map_eq _ _

omit [IsScalarTower ℚ K A] in
/-- The integral basis of the Harris order is linearly independent over `ℚ` in `A`. -/
theorem linearIndependent_rat_integralBasis :
    LinearIndependent ℚ (fun k => (D.harrisHodgePELIntegralBasis C k : A)) := by
  have h : LinearIndependent ℤ (fun k => (D.harrisHodgePELIntegralBasis C k : A)) :=
    (D.harrisHodgePELIntegralBasis C).linearIndependent.map'
      (D.harrisHodgePELIntegralOrder C).val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h

namespace HarrisKottwitzPrimeLocalDatum

variable {D C} {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (hOrder : Dat.order.toSubmodule =
      Submodule.span (PrimeLocalIntegers p) (D.harrisHodgePELIntegralOrder C : Set A))

include hOrder in
/-- Under `hOrder`, each vector of the integral basis of the Harris order lies in the prime-local
order. -/
theorem integralBasis_mem (k : D.IntegralBasisIndex C) :
    (D.harrisHodgePELIntegralBasis C k : A) ∈ Dat.order := by
  change _ ∈ Dat.order.toSubmodule
  rw [hOrder]
  exact Submodule.subset_span (D.harrisHodgePELIntegralBasis C k).2

/-- The integral basis of the Harris order, as a family of the prime-local order. -/
def integralBasisFamily (k : D.IntegralBasisIndex C) : Dat.order :=
  ⟨_, Dat.integralBasis_mem hOrder k⟩

/-- The integral basis family is linearly independent over `ℤ_(p)`. -/
theorem linearIndependent_integralBasisFamily :
    LinearIndependent (PrimeLocalIntegers p) (Dat.integralBasisFamily hOrder) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrArg (fun x : Dat.order => (x : A)) hc
  simp only [AddSubmonoidClass.coe_finsetSum, Dat.coe_smul, ZeroMemClass.coe_zero] at h
  have := Fintype.linearIndependent_iff.1 (linearIndependent_rat_integralBasis D C) _ h k
  exact toRat_injective (p := p) (by rw [this, map_zero])

/-- The integral basis family spans the prime-local order over `ℤ_(p)`. -/
theorem span_integralBasisFamily :
    ⊤ ≤ Submodule.span (PrimeLocalIntegers p) (Set.range (Dat.integralBasisFamily hOrder)) := by
  rintro ⟨x, hx⟩ -
  let N := Submodule.span (PrimeLocalIntegers p) (Set.range (Dat.integralBasisFamily hOrder))
  have hle : Submodule.span (PrimeLocalIntegers p) (D.harrisHodgePELIntegralOrder C : Set A) ≤
      N.map Dat.order.val.toLinearMap := by
    rw [Submodule.span_le]
    intro y hy
    have hy' : y = ∑ k, ((D.harrisHodgePELIntegralBasis C).repr ⟨y, hy⟩ k : PrimeLocalIntegers p) •
        ((Dat.integralBasisFamily hOrder k : Dat.order) : A) := by
      conv_lhs => rw [show y = ((⟨y, hy⟩ : D.harrisHodgePELIntegralOrder C) : A) from rfl,
        ← (D.harrisHodgePELIntegralBasis C).sum_repr ⟨y, hy⟩]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Int.cast_smul_eq_zsmul]
      rfl
    rw [hy']
    refine ⟨∑ k, ((D.harrisHodgePELIntegralBasis C).repr ⟨y, hy⟩ k : PrimeLocalIntegers p) •
      Dat.integralBasisFamily hOrder k,
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
  have hx' : x ∈ N.map Dat.order.val.toLinearMap := by
    apply hle
    rw [← hOrder]
    exact hx
  obtain ⟨y, hy, hyx⟩ := hx'
  have hyx' : y = ⟨x, hx⟩ := Subtype.ext hyx
  exact hyx' ▸ hy

/-- The integral basis of the Harris order is a `ℤ_(p)`-basis of the prime-local order. -/
def integralBasisOrderBasis :
    Module.Basis (D.IntegralBasisIndex C) (PrimeLocalIntegers p) Dat.order :=
  Module.Basis.mk (Dat.linearIndependent_integralBasisFamily hOrder)
    (Dat.span_integralBasisFamily hOrder)

@[simp] theorem coe_integralBasisOrderBasis (k : D.IntegralBasisIndex C) :
    (Dat.integralBasisOrderBasis hOrder k : A) = D.harrisHodgePELIntegralBasis C k := by
  rw [integralBasisOrderBasis, Module.Basis.mk_apply]
  rfl

/-- **The determinant condition in the integral basis.** Let `f` be a polynomial over the
`T`-integers of `K` whose image in `K` is the reflex determinant of the integral basis of the
Harris order, and let `p` be a prime not below `T`. Then Kottwitz's determinant condition for the
prime-local datum is the condition relative to the integral basis and the image of `f` in
`𝒪_K ⊗ ℤ_(p)`. -/
theorem determinantCondition_iff_integralBasis {T : Finset (Global.FinitePlace K)}
    (hp : p ∉ primesBelow K T)
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T : Set (Global.FinitePlace K)).integer K))
    (hf : MvPolynomial.map ((T : Set (Global.FinitePlace K)).integer K).toSubring.subtype f =
      D.integralBasisReflexDeterminant C)
    {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (B : AbelianScheme S) (i : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B) :
    Dat.DeterminantCondition s B i ↔
      DeterminantConditionWith Dat s B i (fun k => Dat.integralBasisOrderBasis hOrder k)
        (MvPolynomial.map (integerToPrimeLocal K T p hp) f) := by
  apply determinantCondition_iff_of_basis
  rw [MvPolynomial.map_map]
  have hcomp : (primeLocalRingOfIntegersToField K p).comp (integerToPrimeLocal K T p hp) =
      ((T : Set (Global.FinitePlace K)).integer K).toSubring.subtype :=
    RingHom.ext fun x => primeLocalRingOfIntegersToField_integerToPrimeLocal hp x
  rw [hcomp, hf]
  exact congrArg (fun a => D.kottwitzReflexDeterminantBaseChange C
      (isCMSection_harrisCMSection E j τ₀) a (D.harrisReflexToCM C).toRingHom)
    (funext fun k => (Dat.coe_integralBasisOrderBasis hOrder k).symm)

end HarrisKottwitzPrimeLocalDatum

end Langlands.Shimura.CentralSimpleUnitaryData
