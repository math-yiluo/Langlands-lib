import Langlands.Covering.KazhdanPatterson.KPArchimedeanSelectedLocalIntegral
import Langlands.Covering.KazhdanPatterson.KPComplexScalarContinuationPair

/-! # The selected continuation at a split complex place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Global hiding InfinitePlace
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open _root_.MeasureTheory
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n m : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1) {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsComplex)
  (S : Finset (FinitePlace K)) {i j : Fin (m + 1)} (hij : i.val + 1 = j.val)

private local instance (s : FinitePlace K) :
    MeasurableSpace (FiniteCompletion K s) := borel _

private local instance (s : NumberField.InfinitePlace K) :
    MeasurableSpace s.Completion := borel _

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "G" => GeneralLinear r ℂ
local notation "V" => (Fin r → ℂ)
local notation "w" => simpleReflection i j
local notation "p" => kpNumberFieldAdelicProjection D
local notation "q" => (Sum.inr ⟨v₀, hv⟩ : ArchimedeanPlaceIndex K)
local notation "v∞" => (Sum.inr v₀ : KTheory.NumberFieldPlace K)
local notation "qS" => kpSelectedInfiniteCoverPlace S v₀
local notation "C₀" => (D.localCocycle v∞).Extension
local notation "L" => D.RestrictedLocalCovers
local notation "E" => D.cocycle.Extension
local notation "P" => kpArchimedeanPlaceModel q
local notation "Q₀" => (P).coveredFactorProjection p
local notation "ι" => ((P).coveredFactor p).subtype
local notation "j₀" => kpSelectedArchimedeanEmbedding q D
local notation "z" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "aCh" => kpLocalHeightCharacter D

set_option quotPrecheck true

variable (C : (D.localCocycle (Sum.inr v₀)).Extension ≃* A × GeneralLinear (m + 1) ℂ)
  (hC : ∀ y, (C y).2 = Matrix.GeneralLinearGroup.map
    (ArchimedeanPlaceModel.ofIsComplex hv).ringEquiv.toRingHom y.right)
  (ε : A →* ℂˣ)

include hC in
private theorem complexUpperSplitting_eq_split
    (u : upperUnipotent r ℂ) :
    kpArchimedeanUpperSplitting D hA q u = j₀ (C.symm (1, u.val)) := by
  let jG : G →* (P).coveredFactor p :=
    (j₀).comp (C.symm.toMonoidHom.comp (MonoidHom.inr A G))
  have hj (g : G) : Q₀ (jG g) = g := by
    change Q₀ (j₀ (C.symm (1, g))) = g
    rw [projection_kpSelectedArchimedeanEmbedding]
    exact (hC (C.symm (1, g))).symm.trans (congrArg Prod.snd (C.apply_symm_apply (1, g)))
  have h : (ι).comp (kpArchimedeanUpperSplitting D hA q) =
      (ι).comp (jG.comp (upperUnipotent r ℂ).subtype) := by
    refine hom_eq_of_pow_surjective (kpNumberFieldAdelicProjection_ker_le_center D)
      (kpNumberFieldAdelicProjection_ker_pow D hA)
      (upperUnipotentPowerEquiv n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)).surjective
      _ _ ?_
    intro x
    change p (ι (kpArchimedeanUpperSplitting D hA q x)) = p (ι (jG x.val))
    calc
      _ = (P).inclusion r (Q₀ (kpArchimedeanUpperSplitting D hA q x)) :=
        ((P).inclusion_coveredFactorProjection p _).symm
      _ = (P).inclusion r (Q₀ (jG x.val)) :=
        congrArg ((P).inclusion r)
          ((projection_kpArchimedeanUpperSplitting D hA q x).trans (hj x.val).symm)
      _ = _ := (P).inclusion_coveredFactorProjection p _
  exact Subtype.ext (DFunLike.congr_fun h u)

include hC in
set_option maxHeartbeats 650000 in
private theorem complexSelectedKernel_eq
    (μ : ∀ s : S, Measure (FiniteCompletion K s.val)) (ν : V) (a x : L)
    (ha : (C (a v∞)).2 = (permutation r ℂ w)⁻¹) (φ : C₀ → ℂ) (F : G → ℂ)
    (hφ : ∀ y, aCh ν v∞ y * φ y = (ε (C y).1 : ℂ) * F (C y).2) :
    let e := kpSelectedArchimedeanInversionEquiv S q hij
    MeasurePreserving e (kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS))
      (kpComplexCoordinateMeasure (InversionRoot w)) ∧
      kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ =
        (fun t : InversionRoot w → ℂ => (ε (C (a v∞ * x v∞)).1 : ℂ) *
          F ((permutation r ℂ w)⁻¹ * ((inversionCoordinates (F := ℂ) w).symm t).val *
            (C (x v∞)).2)) ∘ e := by
  intro e
  let emb := D.localEmbedding v∞
  let ψ : E → ℂ := fun z' => (ε (C (Function.invFun emb z')).1 : ℂ) * F (C (Function.invFun emb z')).2
  have hleft (y : C₀) : Function.invFun (emb : C₀ → E) (emb y) = y :=
    Function.leftInverse_invFun (show Function.Injective (emb : C₀ → E) from
      D.localEmbedding_injective v∞) y
  have ψ_emb (y : C₀) : ψ (emb y) = (ε (C y).1 : ℂ) * F (C y).2 := by
    simp only [ψ, hleft]
  have hψ (y : C₀) : aCh ν v∞ y * φ y = ψ (emb y) := by
    rw [ψ_emb, hφ]
  obtain ⟨hme, hkernel⟩ := kpArchimedeanSelectedLocalIntegral S q hij D hA μ
  refine ⟨hme, (hkernel ν a x φ ψ hψ).trans ?_⟩
  apply congrArg (fun f => f ∘ e)
  funext t
  let b := ((inversionCoordinates w).symm t)
  let u : upperUnipotent r ℂ := ⟨b.val, inversionUnipotent_le_upperUnipotent w b.property⟩
  change ψ (ι (j₀ (a v∞) * kpArchimedeanUpperSplitting D hA q u) * emb (x v∞)) = _
  rw [complexUpperSplitting_eq_split D hA hv C hC u, map_mul]
  change ψ (emb (a v∞) * emb (C.symm (1, b.val)) * emb (x v∞)) = _
  rw [← emb.map_mul, ← emb.map_mul, ψ_emb]
  simp only [map_mul, MulEquiv.apply_symm_apply, Prod.fst_mul, Prod.snd_mul, mul_one, ha]
  rfl

/-- Evaluate a complex scalar continuation on the split covered factor. The coefficient is
the product of those of the inverse Weyl lift and the evaluation point. -/
def kpComplexSelectedValue (a : L) (e : V) (H : V → G → ℂ) (ν : V) (y : C₀) : ℂ :=
  (ε (C (a v∞ * y)).1 : ℂ) * H (ν + e) (C y).2

/-- Transport a complex scalar continuation to selected adelic coordinates using the
actual local Hecke denominator when its weight and exponent are those of the root. -/
def KPComplexSelectedLocalContinuationStatement (_hij : i.val + 1 = j.val) : Prop :=
  (∀ y, (C y).2 = Matrix.GeneralLinearGroup.map (P).ringEquiv.toRingHom y.right) →
  ∀ (μ : ∀ s : S, Measure (FiniteCompletion K s.val)) (a : L),
    (C (a v∞)).2 = (permutation r ℂ w)⁻¹ →
    ∀ (k : Fin r → ℤ) (e : V) (d : ComplexCharacterData),
      d.weight = (n : ℤ) * (k i - k j) → d.exponent = (n : ℂ) * (e i - e j) →
      ∀ (F H : V → G → ℂ), IsKPComplexSelectedContinuation n i j k F H →
      ∀ (φ : C₀ → ℂ),
        (∀ ν y, aCh ν v∞ y * φ y = (ε (C y).1 : ℂ) * F (ν + e) (C y).2) →
        IsKPSelectedLocalContinuation (kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS))
          z d.exponent.re d.lFactor.denominator (kpComplexSelectedValue D C ε a e H)
          (fun x : L => x v∞) (fun ν x => kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ)

set_option maxHeartbeats 940000 in
theorem kpComplexSelectedLocalContinuation :
    KPComplexSelectedLocalContinuationStatement D hA hv S C ε hij := by
  intro hC μ a ha k e d hdw hde F H hH φ hφ
  let Z (ν : V) := (n : ℂ) * ((ν + e) i - (ν + e) j)
  have hZ (ν : V) : Z ν = z ν + d.exponent := by
    simp only [Z, hde, Pi.add_apply]
    ring
  have hRe (ν : V) : (Z ν).re = d.exponent.re + (z ν).re := by
    rw [hZ, Complex.add_re, add_comm]
  have hshift (ν : V) (s : ℂ) :
      gammaComplex.denominator (Z ν + s + (n : ℂ) * ((k j - k i).natAbs : ℂ) / 2) =
        d.lFactor.denominator (z ν + s) := by
    rw [ComplexCharacterData.lFactor, complexTateL, ReciprocalEntire.denominator_shift,
      hZ, hdw, Int.natAbs_mul, Int.natAbs_natCast, ← neg_sub (k i) (k j), Int.natAbs_neg]
    push_cast
    congr 1
    ring
  obtain ⟨hHol, hval⟩ := hH
  refine ⟨fun y => ?_, fun ν hRight x => ?_⟩
  · have hparam : Set.MapsTo (fun ν => ν + e) {ν | -1 < d.exponent.re + (z ν).re}
        {s | -1 < 0 + ((n : ℂ) * (s i - s j)).re} := by
      intro ν hν
      change -1 < d.exponent.re + (z ν).re at hν
      change -1 < 0 + (Z ν).re
      rwa [zero_add, hRe]
    exact ((hHol (C y).2).comp (differentiable_id.add_const e).differentiableOn hparam).const_mul _
  · have hPos : 0 < 0 + (Z ν).re := by simpa only [zero_add, hRe] using hRight
    obtain ⟨hMeas, hInt, hEq⟩ := hval (ν + e) hPos (C (x v∞)).2
    let J (t : InversionRoot w → ℂ) :=
      F (ν + e) ((permutation r ℂ w)⁻¹ * ((inversionCoordinates w).symm t).val * (C (x v∞)).2)
    change Measurable J at hMeas
    change Integrable J (kpComplexCoordinateMeasure (InversionRoot w)) at hInt
    let c₀ : ℂ := (ε (C (a v∞ * x v∞)).1 : ℂ)
    obtain ⟨hme, hkernel⟩ := complexSelectedKernel_eq D hA hv S hij C hC ε μ ν a x ha φ
      (F (ν + e)) (hφ ν)
    let η := kpSelectedArchimedeanInversionEquiv S q hij
    change kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ = (fun t => c₀ * J t) ∘ η at hkernel
    refine ⟨?_, ?_, ?_⟩
    · change Measurable (kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ)
      rw [hkernel]
      exact (hMeas.const_mul c₀).comp hme.measurable
    · change Integrable (kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ)
        (kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS))
      rw [hkernel]
      exact (hme.integrable_comp_emb η.measurableEmbedding).mpr (hInt.const_mul c₀)
    change gammaComplex.denominator (Z ν + 1 + (n : ℂ) * ((k j - k i).natAbs : ℂ) / 2) *
        H (ν + e) (C (x v∞)).2 =
      gammaComplex.denominator (Z ν + (n : ℂ) * ((k j - k i).natAbs : ℂ) / 2) *
        ∫ t, J t ∂(kpComplexCoordinateMeasure (InversionRoot w)) at hEq
    have hshift₀ := hshift ν 0
    rw [add_zero, add_zero] at hshift₀
    rw [hshift ν 1, hshift₀] at hEq
    change d.lFactor.denominator (z ν + 1) * (c₀ * H (ν + e) (C (x v∞)).2) =
      d.lFactor.denominator (z ν) *
        ∫ t, kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ t
          ∂(kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS))
    have htransport :
        (∫ t, kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ t
          ∂(kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS))) =
        c₀ * ∫ t, J t ∂(kpComplexCoordinateMeasure (InversionRoot w)) := calc
      _ = ∫ t, ((fun y => c₀ * J y) ∘ η) t
          ∂(kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS)) :=
        congrArg (fun f => ∫ t, f t ∂(kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS)))
          hkernel
      _ = ∫ t, c₀ * J t ∂(kpComplexCoordinateMeasure (InversionRoot w)) :=
        hme.integral_comp' (fun t => c₀ * J t)
      _ = _ := integral_const_mul _ _
    rw [htransport]
    rw [← mul_left_comm c₀, hEq, mul_left_comm c₀]

end Langlands.KazhdanPatterson
