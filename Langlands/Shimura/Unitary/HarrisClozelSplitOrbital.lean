import Langlands.BaseChange.CyclicProductConvolution
import Langlands.Shimura.Unitary.DivisionAdelicInvolutionLocal
import Langlands.Shimura.Unitary.DivisionAdelicInvolutionRational

/-! # The split-place orbital comparison for Clozel's involution -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology
open Langlands.BaseChange Langlands.QuotientIntegration

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (e : H ≃ₜ* G)

/-- The involution on two factors that exchanges them by a group isomorphism and its inverse. -/
def exchangeTwist : G × H ≃ₜ* G × H where
  toFun x := (e x.2, e.symm x.1)
  invFun x := (e x.2, e.symm x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp
  continuous_toFun := (e.continuous.comp continuous_snd).prodMk
    (e.symm.continuous.comp continuous_fst)
  continuous_invFun := (e.continuous.comp continuous_snd).prodMk
    (e.symm.continuous.comp continuous_fst)

@[simp] theorem exchangeTwist_apply (x : G × H) :
    exchangeTwist e x = (e x.2, e.symm x.1) := rfl

/-- The points fixed by the exchange are the graph of the inverse identification. -/
theorem exchangeTwist_fixed_iff (x : G × H) :
    exchangeTwist e x = x ↔ x.2 = e.symm x.1 := by
  constructor
  · intro h
    exact (congrArg Prod.snd h).symm
  · intro h
    exact Prod.ext (by rw [exchangeTwist_apply, h, e.apply_symm_apply]) h.symm

private def exchangeCoordinates : G × H ≃ₜ* (Fin 2 → G) :=
  ContinuousMulEquiv.mk'
    ((Homeomorph.prodCongr (Homeomorph.refl G) e.toHomeomorph).trans
      (Homeomorph.finTwoArrow (X := G)).symm) (by
        intro x y
        funext i
        fin_cases i <;> simp [Homeomorph.finTwoArrow, finTwoArrowEquiv])

@[simp] private theorem exchangeCoordinates_zero (x : G × H) :
    exchangeCoordinates e x 0 = x.1 := rfl

@[simp] private theorem exchangeCoordinates_one (x : G × H) :
    exchangeCoordinates e x 1 = e x.2 := rfl

private theorem exchange_shift (x : G × H) (i : Fin 1) :
    exchangeCoordinates e (exchangeTwist e x) i.castSucc = exchangeCoordinates e x i.succ := by
  fin_cases i
  rfl

private theorem exchange_wrap (x : G × H) :
    exchangeCoordinates e (exchangeTwist e x) (Fin.last 1) =
      MonoidHom.id G (exchangeCoordinates e x 0) := by
  change e (e.symm x.1) = x.1
  exact e.apply_symm_apply _

/-- The norm on the factor at the chosen split place is the product of the two identified
components in order. -/
abbrev exchangeNorm (δ : G × H) : G := (List.ofFn (exchangeCoordinates e δ)).prod

@[simp] theorem exchangeNorm_apply (δ : G × H) : exchangeNorm e δ = δ.1 * e δ.2 := by
  rw [exchangeNorm, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp

local notation "θ" => MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (exchangeTwist e))
local notation "C[" δ "]" => twistedCentralizer θ δ
local notation "Z[" δ "]" => twistedCentralizer (MonoidHom.id G) (exchangeNorm e δ)

/-- The local twisted centralizer identifies with the ordinary centralizer of the norm. -/
def exchangeCentralizerEquiv [IsTopologicalGroup G] (δ : G × H) : C[δ] ≃ₜ* Z[δ] :=
  cyclicProductCentralizerEquiv (exchangeCoordinates e) θ (MonoidHom.id G)
    (exchange_shift e) (exchange_wrap e) δ

section Integral

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [SecondCountableTopology G]

private theorem exchangeCoordinates_measurePreserving {μ : Measure G} [SigmaFinite μ]
    {ν : Measure H} [SigmaFinite ν] (he : MeasurePreserving e ν μ) :
    MeasurePreserving (exchangeCoordinates e) (μ.prod ν) (Measure.pi (fun _ : Fin 2 => μ)) := by
  exact ((measurePreserving_finTwoArrow μ).symm
    (Homeomorph.finTwoArrow (X := G)).toMeasurableEquiv).comp
    ((MeasurePreserving.id μ).prod he)

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [BorelSpace H]
  [T2Space G] [LocallyCompactSpace G]

/-- With product Haar measure and corresponding centralizer measures, the split twisted
orbital integral of a tensor is the ordinary orbital integral of the convolution of the two
identified factors, at the norm of the twisted element. -/
theorem exchangeTwistedOrbitalIntegral (δ : G × H) {μ : Measure G} [μ.IsHaarMeasure]
    {ν : Measure H} [SigmaFinite ν] (hμ : MeasurePreserving e ν μ)
    {μC : Measure C[δ]} [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    {μZ : Measure Z[δ]} [μZ.IsHaarMeasure] [μZ.IsMulRightInvariant]
    {νC : Measure (LeftQuotient C[δ])} {νZ : Measure (LeftQuotient Z[δ])}
    (hνC : IsCompatible C[δ] (μ.prod ν) μC νC) (hνZ : IsCompatible Z[δ] μ μZ νZ)
    (hC : MeasurePreserving (exchangeCentralizerEquiv e δ) μC μZ)
    (hOrbit : IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id G) (exchangeNorm e δ) id))
    (φ : G → ℂ) (ψ : H → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ) :
    twistedOrbitalIntegral θ δ νC (fun x => φ x.1 * ψ x.2) =
      orbitalIntegral (exchangeNorm e δ) νZ (Hecke.convolutionIntegral μ φ (ψ ∘ e.symm)) := by
  let f : Fin 2 → G → ℂ := ![φ, ψ ∘ e.symm]
  have hf (i : Fin 2) : Continuous (f i) := by
    fin_cases i
    · exact hφ
    · exact hψ.comp e.symm.continuous
  have hfc (i : Fin 2) : HasCompactSupport (f i) := by
    fin_cases i
    · exact hφc
    · exact hψc.comp_homeomorph e.symm.toHomeomorph
  have h := cyclicProductConvolutionOrbitalIntegral_eq (exchangeCoordinates e) θ (MonoidHom.id G)
    (exchange_shift e) (exchange_wrap e) δ (exchangeTwist e).continuous continuous_id
    (exchangeCoordinates_measurePreserving e hμ) hνC hνZ hC hOrbit f hf hfc
  have htensor : (fun x : G × H => ∏ i, f i (exchangeCoordinates e x i)) =
      fun x => φ x.1 * ψ x.2 := by
    funext x
    simp [Fin.prod_univ_two, f, Function.comp_def]
  have hconv : splitFiberConvolution μ f = Hecke.convolutionIntegral μ φ (ψ ∘ e.symm) := by
    funext y
    rw [splitFiberConvolution_succ μ f hf hfc]
    congr 1
    funext z
    rw [splitFiberConvolution_zero]
    rfl
  rw [htensor, hconv] at h
  exact h

end Integral
end Langlands.TraceFormula

namespace Langlands.Shimura.HarrisClozel

open NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open Langlands.TraceFormula
open scoped CategoryTheory.MonObj

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [NumberField.IsTotallyReal E₀]
  [Field E] [NumberField E] [NumberField.IsTotallyComplex E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E₀ E A n) [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := E) (A := A)
local notation "Gp[" p "]" => PlaceGroupPoints E Gd (Sum.inr p)

set_option backward.isDefEq.respectTransparency false in
/-- The map of division-group points from a conjugate completion to the chosen completion,
with the actual finite-place topologies. -/
def divisionLocalInvolutionContinuous (p : Langlands.Global.FinitePlace E) :
    Gp[conjFinitePlace E₀ p] ≃ₜ* Gp[p] := by
  let c := (cmConjugation E₀ E).toRingEquiv
  letI : IsTopologicalRing (FiniteCompletion E (conjFinitePlace E₀ p)) :=
    placeCompletion.isTopologicalRing E (Sum.inr (conjFinitePlace E₀ p))
  letI : IsTopologicalRing (FiniteCompletion E p) := placeCompletion.isTopologicalRing E (Sum.inr p)
  exact (semilinearInvolution D).pointsContinuousEquiv (Module.finBasis E A) (finiteCompletionEquiv c p)
    (isConjCompatible_finiteCompletionEquiv D p) (continuous_finiteCompletionEquiv c p)
    (continuous_finiteCompletionEquiv_symm c p)

omit [NumberField E₀] [IsScalarTower E₀ E A] in
@[simp] theorem divisionLocalInvolutionContinuous_apply (p : Langlands.Global.FinitePlace E)
    (x : Gp[conjFinitePlace E₀ p]) :
    divisionLocalInvolutionContinuous D p x = divisionLocalInvolution D p x := rfl

variable [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]

set_option maxRecDepth 4096 in
/-- At a pair of distinct conjugate places the adelic involution is the exchange involution
on the product of the two actual local groups. -/
theorem divisionAdelicInvolution_of_conjugatePair (p : Langlands.Global.FinitePlace E)
    (hp : p ≠ conjFinitePlace E₀ p) (x : Gp[p] × Gp[conjFinitePlace E₀ p]) :
    let j := fun y : Gp[p] × Gp[conjFinitePlace E₀ p] =>
      AdelicGroupPoints.ofPlace E Gd (.inr p) y.1 *
        AdelicGroupPoints.ofPlace E Gd (.inr (conjFinitePlace E₀ p)) y.2
    divisionAdelicInvolution D (j x) = j (exchangeTwist (divisionLocalInvolutionContinuous D p) x) := by
  let e := divisionLocalInvolutionContinuous D p
  let jp := AdelicGroupPoints.ofPlace E Gd (.inr p)
  let jq := AdelicGroupPoints.ofPlace E Gd (.inr (conjFinitePlace E₀ p))
  let θ := divisionAdelicInvolution D
  have hq (y : Gp[conjFinitePlace E₀ p]) : θ (jq y) = jp (e y) :=
    (divisionAdelicInvolution_ofPlace D p y).trans
      (congrArg jp (divisionLocalInvolutionContinuous_apply D p y).symm)
  have hp' (y : Gp[p]) : θ (jp y) = jq (e.symm y) := by
    have h := congrArg θ (hq (e.symm y))
    simpa only [θ, divisionAdelicInvolution_involutive, e.apply_symm_apply] using h.symm
  change θ (jp x.1 * jq x.2) = jp (e x.2) * jq (e.symm x.1)
  rw [map_mul, hp', hq]
  exact (AdelicGroupPoints.ofPlace_commute E Gd _ _
    (fun h => hp (Sum.inr_injective h)) (e x.2) (e.symm x.1)).eq.symm

end Langlands.Shimura.HarrisClozel
