import Langlands.Covering.KazhdanPatterson.KPPlaceSetJacquetFactorization
import Langlands.Covering.KazhdanPatterson.KPStarSectionExchange
import Langlands.Covering.HaarProjectionSwap

/-!
# Comparing the Jacquet integral with the integral over `G̃_𝔸(S)`

For a pure tensor `f` whose local factor `F v` at every place `v` outside a finite set `S` of
places (containing the archimedean places, with every place outside `S` tame) equals `1` on
`D.liftedLevel v` and agrees with a given function `Φ v`, the Jacquet
integral `J` of `f_ν` at the image of a family `x` and the integral `Λ_S` over `G̃_𝔸(S)` at the
image of the restriction of `x` to `S` satisfy, for every function `a'` of the coordinates,
`J · κ = Λ_S · β`, where `κ` and `β` are integrals of `a'(1_S • Y)` against the factors outside `S`
(`kpAwayWhittakerFactor`) and do not involve `f`. The identity comes from the factorization of the
integrands along `1_S` and the exchange of the complementary parts of two Haar integrals
(`integral_projection_mul_integral_projection_swap`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

section Adeles

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹

/-- The adeles whose components at every place outside `S` are integral. -/
def kpAwayIntegralAdeles (S : Set V) : AddSubgroup (Adeles K) where
  carrier := {a | ∀ v ∉ S, kpAdeleEval v a ∈ O v}
  zero_mem' := fun v _ => by
    rw [map_zero]
    exact zero_mem _
  add_mem' := fun ha hb v hv => by
    rw [map_add]
    exact add_mem (ha v hv) (hb v hv)
  neg_mem' := fun ha v hv => by
    rw [map_neg]
    exact neg_mem (ha v hv)

theorem mem_kpAwayIntegralAdeles {S : Set V} {a : Adeles K} :
    a ∈ kpAwayIntegralAdeles S ↔ ∀ v ∉ S, kpAdeleEval v a ∈ O v :=
  Iff.rfl

/-- The adeles integral outside `S` form an open subgroup: it contains the open subgroup of adeles
with integral finite part. -/
theorem isOpen_kpAwayIntegralAdeles (S : Set V) :
    IsOpen (kpAwayIntegralAdeles S : Set (Adeles K)) := by
  apply AddSubgroup.isOpen_of_mem_nhds (g := 0)
  have ho : IsOpen {a : Adeles K | a.2 ∈ integralFiniteAdeles K} :=
    (isOpen_integralFiniteAdeles K).preimage continuous_snd
  refine Filter.mem_of_superset (ho.mem_nhds (show (0 : Adeles K).2 ∈ integralFiniteAdeles K from
    zero_mem _)) fun a ha v _ => ?_
  rcases v with w | w
  · exact (kpAdeleEval_inl_mem_iff w a).mpr ((mem_integralFiniteAdeles K a.2).mp ha w)
  · exact Subring.mem_top _

/-- The integral `∫ a'(1_S • Y) c(Y - 1_S • Y) dY` for the product of copies of `μ` on the
coordinates `Y`. -/
def kpPlaceSetSplitIntegral (μ : @Measure (Adeles K) (borel (Adeles K))) (S : Set V)
    (a' c : (W → Adeles K) → ℂ) : ℂ :=
  letI : MeasurableSpace (Adeles K) := borel _
  ∫ Y, a' (kpPlaceSetIdempotent S • Y) * c (Y - kpPlaceSetIdempotent S • Y)
    ∂(Measure.pi fun _ => μ)

end Adeles

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹

/-- If every place outside `S` is tame, the coordinates `Y` whose lift lies in `G̃_𝔸(S)` form a
measurable set: the coordinates integral outside `S`. -/
theorem measurableSet_coverMap_kpWeylUnipotentFamily_mem {S : Finset V}
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n) :
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    MeasurableSet {Y : W → Adeles K |
      D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D S} := by
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have h : {Y : W → Adeles K | D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D S} =
      ⋂ q, (fun Y : W → Adeles K => Y q) ⁻¹'
        (kpAwayIntegralAdeles (K := K) (S : Set V) : Set (Adeles K)) := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe,
      mem_kpAwayIntegralAdeles]
    rw [coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hS]
    exact ⟨fun h q v hv => h v hv q, fun h v hv q => h q v hv⟩
  rw [h]
  exact MeasurableSet.iInter fun q =>
    measurable_pi_apply q (isOpen_kpAwayIntegralAdeles _).measurableSet

variable (Φ : ∀ v, (D.localCocycle v).Extension → ℂ)

/-- **Comparison of the Jacquet integral with the integral over `G̃_𝔸(S)`.** Let `S` be a finite
set of places containing the archimedean places with every place outside `S` tame, and `f` a pure
tensor, `f (D.coverMap x) = ∏ᶠ v, F v (x v)`, such that at every place `v` outside `S` the factor
`F v` equals `1` on `D.liftedLevel v` and equals `Φ v`. Let `xb` be a family whose image is
`σ(w₀)⁻¹`. Then for every family `x` and every function `a'` of the coordinates,
`J(D.coverMap x) · κ = Λ_S(D.coverMap (D.restrictIn S x)) · β(x)`, where `J` is the Jacquet integral
of `f_ν`, `Λ_S` its integral over `G̃_𝔸(S)`, and
`κ = ∫ a'(1_S • Y) 1_{G̃_𝔸(S)}(ñ(Z)) kpAwayWhittakerFactor(xb, Z)`,
`β(x) = ∫ a'(1_S • Y) kpAwayWhittakerFactor(x · xb, Z)` with `Z = Y - 1_S • Y`. -/
theorem kpJacquetIntegral_mul_eq_kpPlaceSetWhittakerIntegral_mul
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : letI : MeasurableSpace (Adeles K) := borel (Adeles K); μ.IsAddHaarMeasure)
    {S : Finset V} (hSt : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n)
    (hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S)
    (f : D.cocycle.Extension → ℂ) (F : ∀ v, (D.localCocycle v).Extension → ℂ)
    (hF : ∀ v ∉ S, ∀ k ∈ D.liftedLevel v, F v k = 1)
    (hf : ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, F v (x v))
    (hΦ : ∀ v ∉ S, F v = Φ v) (ν : Fin r → ℂ) (ψ : AddChar (Adeles K) Circle)
    (x xb : D.RestrictedLocalCovers)
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    (a' : (W → Adeles K) → ℂ) :
    letI := D.adelicTopology
    kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) (D.coverMap x) *
      kpPlaceSetSplitIntegral μ (S : Set V) a'
        (Set.indicator {Z | D.coverMap (kpWeylUnipotentFamily D hA Z) ∈ kpPlaceSetCover D S}
          (kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ xb)) =
    kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (kpPlaceSetCover D S : Set D.cocycle.Extension)
        (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν)
        (D.coverMap (D.restrictIn (S : Set V) x)) *
      kpPlaceSetSplitIntegral μ (S : Set V) a'
        (kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ (x * xb)) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have := hμ
  let P : (W → Adeles K) →+ (W → Adeles K) :=
    { toFun := fun Y => kpPlaceSetIdempotent (S : Set V) • Y
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have hPY : ∀ Y, P Y = kpPlaceSetIdempotent (S : Set V) • Y := fun Y => rfl
  have hP : Continuous P := continuous_const_smul _
  have hPP : ∀ Y, P (P Y) = P Y := fun Y => by
    rw [hPY, hPY, smul_smul, kpPlaceSetIdempotent_mul_self]
  let G : Set (W → Adeles K) :=
    {Z | D.coverMap (kpWeylUnipotentFamily D hA Z) ∈ kpPlaceSetCover D S}
  let a : (W → Adeles K) → ℂ := fun Z =>
    flatBorelFamily (kpNumberFieldAdelicProjection D) f ν
        (D.coverMap (D.restrictIn (S : Set V) (x * xb) * kpWeylUnipotentFamily D hA Z)) *
      ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Z)) : Circle) : ℂ)
  let b := kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ (x * xb)
  let c := G.indicator (kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ xb)
  have hfac := flatBorelFamily_coverMap_mul_kpWeylUnipotentFamily D hA Φ S.finite_toSet hSinf f F
    hF hf hΦ ν ψ
  have hJ : kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) (D.coverMap x) =
      ∫ Y, a (P Y) * b (Y - P Y) ∂(Measure.pi fun _ => μ) := by
    rw [kpJacquetIntegral]
    congr 1
    funext Y
    rw [kpJacquetIntegrand_coverMap D hA hOpen hπ σ hσ ψ _ x xb hxb Y, hfac]
    rfl
  have hset : {Y : W → Adeles K | borelUnipotentLift
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (weylInversionMatrix Fin.revPerm Y) ∈
      (kpPlaceSetCover D S : Set D.cocycle.Extension)} = G := by
    ext Y
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, G,
      borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ]
    rfl
  have hΛ : kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
      (kpPlaceSetCover D S : Set D.cocycle.Extension)
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν)
      (D.coverMap (D.restrictIn (S : Set V) x)) =
      ∫ Y, a (P Y) * c (Y - P Y) ∂(Measure.pi fun _ => μ) := by
    rw [kpPlaceSetWhittakerIntegral_eq_setIntegral, hset,
      ← integral_indicator (measurableSet_coverMap_kpWeylUnipotentFamily_mem D hA hSt)]
    congr 1
    funext Y
    have hmem : Y - P Y ∈ G ↔ Y ∈ G :=
      coverMap_kpWeylUnipotentFamily_sub_mem_kpPlaceSetCover_iff D hA hSt Y
    simp only [c]
    by_cases hY : Y ∈ G
    · rw [Set.indicator_of_mem hY, Set.indicator_of_mem (hmem.mpr hY),
        kpJacquetIntegrand_coverMap D hA hOpen hπ σ hσ ψ _ _ xb hxb Y, hfac,
        restrictIn_restrictIn_mul, kpAwayWhittakerFactor_restrictIn_mul]
      rfl
    · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem (mt hmem.mp hY), mul_zero]
  have hswap := Langlands.Covering.integral_projection_mul_integral_projection_swap
    (Measure.pi fun _ => μ) P hP hPP a a' b c
  rw [kpPlaceSetSplitIntegral, kpPlaceSetSplitIntegral, hJ, hΛ]
  exact hswap

end Cover

end Langlands.KazhdanPatterson
