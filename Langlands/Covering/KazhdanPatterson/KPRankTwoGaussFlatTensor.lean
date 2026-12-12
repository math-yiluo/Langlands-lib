import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussTorusSum
import Langlands.Covering.KazhdanPatterson.KPFlatTensorSphericalFactors
import Langlands.Covering.KazhdanPatterson.KPFlatWhittakerUnfolding

/-! # Flat deformation of the rank-two Whittaker tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open Filter
open NumberField (InfinitePlace IsTotallyComplex)
open Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear (upperUnipotent)
open Langlands.Archimedean (unitaryCompact)
open Langlands.GeneralLinear.Iwasawa (diagonalUnits)
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "P" => Fin 2 → ℂ
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "π" => kpNumberFieldAdelicProjection D

private theorem gaussLocalHeight_inl_mul (v : V) (ν : P) (a : rootsOfUnity n K)
    (g : E[v]) :
    kpLocalEmbeddedIwasawaHeight D v ν (inl ((D).localCocycle v) a * g) =
      kpLocalEmbeddedIwasawaHeight D v ν g := by
  rw [kpLocalEmbeddedIwasawaHeight, kpLocalHeightCharacter, map_mul, map_mul,
    RestrictedProductCocycleData.localEmbedding_inl, kpNumberFieldAdelicProjection_inl, one_mul]
  rfl

/-- The locally deformed tensor is genuine for the original coefficient character. -/
theorem gaussFlatLocalTensorFactor_isGenuine {ε : rootsOfUnity n K →* ℂˣ}
    {F : ∀ v : V, E[v] → ℂ} (hF : (D).IsGenuineLocalFactors ε F) (ν : P) :
    (D).IsGenuineLocalFactors ε (kpFlatLocalTensorFactor D F ν) where
  genuine v a z := by
    simp only [kpFlatLocalTensorFactor, C.gaussLocalHeight_inl_mul, hF.genuine]
    ring
  eventually_eq_one := by
    filter_upwards [hF.eventually_eq_one] with v hv k hk
    simp only [kpFlatLocalTensorFactor, kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel D v ν hk,
      hv k hk, mul_one]

/-- The deformed rational torus sum written using the deformed local tensor factors. -/
def gaussWhittakerFlatTorusSum (F : ∀ v : V, E[v] → ℂ) (ν : P) : (D).cocycle.Extension → ℂ :=
  C.gaussWhittakerTorusSum (kpFlatLocalTensorFactor D F ν)

set_option maxHeartbeats 800000 in
/-- Local height multiplication in the tensor factors gives the canonical flat family of
Eisenstein sections through their rational torus sum. -/
theorem gaussWhittakerFlatTorusSum_eq {ε : rootsOfUnity n K →* ℂˣ}
    {F : ∀ v : V, E[v] → ℂ} (hF : (D).IsGenuineLocalFactors ε F) (ν : P) :
    flatBorelFamily π (C.gaussWhittakerTorusSum F) ν = C.gaussWhittakerFlatTorusSum F ν := by
  have hlocal (g : (D).cocycle.Extension) :
      flatBorelFamily π ((D).restrictedTensor F) ν g =
        (D).restrictedTensor (kpFlatLocalTensorFactor D F ν) g := by
    obtain ⟨x, rfl⟩ := (D).coverMap_surjective g
    let B : Set V := {v | ¬ ∀ k ∈ (D).liftedLevel v, F v k = 1}
    have hB : B.Finite := eventually_cofinite.mp hF.eventually_eq_one
    rw [(C.gaussFlatLocalTensorFactor_isGenuine hF ν).restrictedTensor_coverMap]
    exact flatBorelFamily_coverMap_eq_finprod D ν F hB
      (fun v hv => not_not.mp hv) hF.restrictedTensor_coverMap x
  funext g
  unfold gaussWhittakerFlatTorusSum gaussWhittakerTorusSum
  rw [flatBorelFamily_eq_tsum_rational_borel_mul C.projection_rationalLift
    (fun t => diagonalMatrixUnits K (Quotient.out t))
    (fun t => diagonalMatrixUnits_mem_singletons_parabolic (Quotient.out t))
    (f := (D).restrictedTensor F) (g := g) rfl ν]
  exact tsum_congr fun t => hlocal _

variable [IsTotallyComplex K]

local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "J[" p "]" => C.gaussComplexCoverEquiv (IsTotallyComplex.isComplex p)

set_option maxHeartbeats 700000 in
private theorem gaussLocalHeight_complex_iwasawa (p : InfinitePlace K) (ν : P)
    (a : Fin 2 → ℂˣ) (u : upperUnipotent 2 ℂ) {κ : G} (hκ : κ ∈ unitaryCompact ℂ 2) :
    kpLocalEmbeddedIwasawaHeight D (.inr p) ν (C.gaussComplexSplitting p
      ((diagonalUnits a : G) * (u : G) * κ)) =
      ∏ i, ((‖(a i : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ ν i := by
  classical
  let A : InfinitePlace K → Fin 2 → ℂˣ := Pi.mulSingle p a
  let U : InfinitePlace K → upperUnipotent 2 ℂ := Pi.mulSingle p u
  let b : InfinitePlace K → G := Pi.mulSingle p κ
  have hb (q : InfinitePlace K) : b q ∈ unitaryCompact ℂ 2 := by
    by_cases h : q = p
    · subst q
      simpa only [b, Pi.mulSingle_eq_same] using hκ
    · simpa only [b, Pi.mulSingle_eq_of_ne h] using (unitaryCompact ℂ 2).one_mem
  have he : (fun q => (diagonalUnits (A q) : G) * (U q : G) * b q) =
      Pi.mulSingle p ((diagonalUnits a : G) * (u : G) * κ) := by
    funext q
    by_cases h : q = p
    · subst q
      simp only [A, U, b, Pi.mulSingle_eq_same]
    · simp [A, U, b, Pi.mulSingle_eq_of_ne h]
  have hh := borelIwasawaHeightCharacter_projection_kpAdelicComplexLift
    (j := C.gaussComplexSplitting) C.gaussComplexSplitting_projection A U hb ν
  rw [he, kpAdelicComplexLift, MonoidHom.noncommPiCoprod_mulSingle, MonoidHom.comp_apply,
    Finset.prod_eq_single p] at hh
  · simpa only [A, Pi.mulSingle_eq_same, kpLocalEmbeddedIwasawaHeight, kpLocalHeightCharacter]
      using hh
  · intro q _ h
    simp [A, Pi.mulSingle_eq_of_ne h]
  · simp

set_option maxHeartbeats 900000 in
/-- At a complex place the local flat deformation shifts the principal-series exponent by `ν`. -/
theorem gaussFlatLocalTensorFactor_complex (ε : rootsOfUnity n K →* ℂˣ) (p : InfinitePlace K)
    {k : Fin 2 → ℤ} {F : P → G → ℂ} (hF : IsKPComplexFlatFamily k F) (e ν : P)
    (f : ∀ v : V, E[v] → ℂ) (hf : f (.inr p) = C.gaussComplexTestVector ε p (F e)) :
    kpFlatLocalTensorFactor D f ν (.inr p) = C.gaussComplexTestVector ε p (F (e + ν)) := by
  funext z
  let x := (J[p] z).2
  let a := (J[p] z).1
  have hz : z = inl ((D).localCocycle (.inr p)) a * C.gaussComplexSplitting p x := by
    apply J[p].injective
    rw [map_mul, C.gaussComplexCoverEquiv_inl, C.gaussComplexCoverEquiv_apply_splitting]
    exact Prod.ext (mul_one a).symm (one_mul x).symm
  obtain ⟨d, u, κ, hκ, hx⟩ :=
    Langlands.Archimedean.ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  have hheight : kpLocalEmbeddedIwasawaHeight D (.inr p) ν z =
      ∏ i, ((‖(d i : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ ν i := by
    rw [hz, C.gaussLocalHeight_inl_mul, hx, C.gaussLocalHeight_complex_iwasawa p ν d u hκ]
  have hshift := hF.apply_add_iwasawa e ν d u hκ
  rw [← hx] at hshift
  rw [kpFlatLocalTensorFactor, hf, hheight, gaussComplexTestVector, gaussComplexTestVector,
    kpRankTwoGaussComplexCoverSection, kpRankTwoGaussComplexCoverSection, hshift]
  ring

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
