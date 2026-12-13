import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalJacquetIntegral
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicComparison
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL
import Langlands.GroupTheory.NilpotentPowerSection
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # Vanishing of the rank-two local Jacquet integrals

In the setting of Theorem II.3.1 of Kazhdan and Patterson, *Metaplectic forms* (p. 131), the
local Jacquet integral at a finite place `v` of a section that is right invariant under the
level vanishes at a torus element `h` with projection `diag(a, b)` once `|a / b|_v` exceeds a
constant `c'_v` depending only on `v`, and `c'_v = 1` outside `S`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Global.HeckeFunctionalEquation (finiteAdditiveInclusion)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u w

section Abstract

/-- If translating the variable by `s` does not change the section values, then the local
Jacquet integral is multiplied by `ψ(-s)`; so it vanishes when `ψ(s) ≠ 1`. -/
theorem kpRankTwoWhittakerLocalJacquetIntegral_eq_zero_of_shift
    {F : Type u} [Field F] [MeasurableSpace F] [MeasurableAdd F] {E : Type w} [Group E]
    (u : Multiplicative F →* E) (ψ : AddChar F Circle) (μ : Measure F) [μ.IsAddRightInvariant]
    (f₀ : E → ℂ) (η w₀ h : E) {s : F} (hs : ψ s ≠ 1)
    (hf : ∀ x, f₀ (η * w₀ * u (Multiplicative.ofAdd (x + s)) * h) =
      f₀ (η * w₀ * u (Multiplicative.ofAdd x) * h)) :
    kpRankTwoWhittakerLocalJacquetIntegral u ψ μ f₀ η w₀ h = 0 := by
  unfold kpRankTwoWhittakerLocalJacquetIntegral
  set I := ∫ x, ((ψ (-x) : Circle) : ℂ) * f₀ (η * w₀ * u (Multiplicative.ofAdd x) * h) ∂μ
    with hI
  have hkey : I = ((ψ (-s) : Circle) : ℂ) * I := by
    calc I = ∫ x, ((ψ (-(x + s)) : Circle) : ℂ) *
          f₀ (η * w₀ * u (Multiplicative.ofAdd (x + s)) * h) ∂μ :=
          (integral_add_right_eq_self (μ := μ) (fun x => ((ψ (-x) : Circle) : ℂ) *
            f₀ (η * w₀ * u (Multiplicative.ofAdd x) * h)) s).symm
      _ = ∫ x, ((ψ (-s) : Circle) : ℂ) * (((ψ (-x) : Circle) : ℂ) *
          f₀ (η * w₀ * u (Multiplicative.ofAdd x) * h)) ∂μ := by
          congr 1
          funext x
          rw [hf, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
          ring
      _ = ((ψ (-s) : Circle) : ℂ) * I := integral_const_mul _ _
  have hne : ((ψ (-s) : Circle) : ℂ) ≠ 1 := by
    intro h1
    apply hs
    have h2 : ψ (-s) = 1 := Circle.coe_eq_one.mp h1
    rwa [AddChar.map_neg_eq_inv, inv_eq_one] at h2
  have h0 : (1 - ((ψ (-s) : Circle) : ℂ)) * I = 0 := by
    rw [sub_mul, one_mul, ← hkey, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Two homomorphisms from the additive group of a field in which `N` is invertible agree if
they agree after a homomorphism whose kernel is central and killed by `N`. -/
theorem multiplicativeHom_eq_of_map_eq {F : Type*} [Field F] {E G : Type*} [Group E] [Group G]
    (q : E →* G) (N : ℕ) (hN : (N : F) ≠ 0) (hc : q.ker ≤ Subgroup.center E)
    (hk : ∀ z ∈ q.ker, z ^ N = 1) (α β : Multiplicative F →* E) (h : ∀ x, q (α x) = q (β x)) :
    α = β := by
  refine MonoidHom.ext fun x => ?_
  let y : Multiplicative F := Multiplicative.ofAdd ((N : F)⁻¹ * Multiplicative.toAdd x)
  have hy : y ^ N = x := by
    change Multiplicative.ofAdd (N • ((N : F)⁻¹ * Multiplicative.toAdd x)) = x
    rw [← Nat.cast_smul_eq_nsmul F, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN, one_mul,
      ofAdd_toAdd]
  rw [← hy, map_pow, map_pow]
  exact pow_eq_of_map_eq_of_central_kernel N q hc hk (h y)

/-- The entries of an upper unipotent `2 × 2` matrix lie in a subring once the corner entry does. -/
theorem upperUnipotent_two_entry_mem {R : Type*} [CommRing R] (O : Subring R)
    {g : GeneralLinear 2 R} (hg : g ∈ GeneralLinear.upperUnipotent 2 R)
    (h01 : (g : Matrix (Fin 2) (Fin 2) R) 0 1 ∈ O) (i j : Fin 2) :
    (g : Matrix (Fin 2) (Fin 2) R) i j ∈ O := by
  have e00 : (g : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := hg.2 0
  have e11 : (g : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := hg.2 1
  have e10 : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := hg.1 (by decide)
  fin_cases i <;> fin_cases j <;> simp [e00, e11, e10, h01]

/-- Conjugating a lifted upper unipotent parametrization by an element with diagonal projection
`diag(a, b)` rescales the parameter by `a / b`. -/
theorem conj_eq_of_projection_diagonal {F : Type*} [Field F] {E : Type*} [Group E]
    (q : E →* GeneralLinear 2 F) (N : ℕ) (hN : (N : F) ≠ 0) (hc : q.ker ≤ Subgroup.center E)
    (hk : ∀ z ∈ q.ker, z ^ N = 1) (u : Multiplicative F →* E)
    (hu : ∀ x, q (u x) ∈ GeneralLinear.upperUnipotent 2 F ∧
      (q (u x) : Matrix (Fin 2) (Fin 2) F) 0 1 = Multiplicative.toAdd x)
    (h : E) (h01 : (q h : Matrix (Fin 2) (Fin 2) F) 0 1 = 0)
    (h10 : (q h : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (t : F) :
    h * u (Multiplicative.ofAdd t) * h⁻¹ = u (Multiplicative.ofAdd
      (t * ((q h : Matrix (Fin 2) (Fin 2) F) 0 0 / (q h : Matrix (Fin 2) (Fin 2) F) 1 1))) := by
  have hdet : (q h : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
  have hb : (q h : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  have hent (x : Multiplicative F) :
      (q (u x) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 ∧
      (q (u x) : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 ∧
      (q (u x) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      (q (u x) : Matrix (Fin 2) (Fin 2) F) 0 1 = Multiplicative.toAdd x :=
    ⟨(hu x).1.2 0, (hu x).1.2 1, (hu x).1.1 (by decide), (hu x).2⟩
  let α : Multiplicative F →* E := (MulAut.conj h).toMonoidHom.comp u
  let β : Multiplicative F →* E :=
    u.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight
      ((q h : Matrix (Fin 2) (Fin 2) F) 0 0 / (q h : Matrix (Fin 2) (Fin 2) F) 1 1)))
  have hαβ : α = β := by
    refine multiplicativeHom_eq_of_map_eq q N hN hc hk α β fun x => ?_
    change q (h * u x * h⁻¹) = q (u (Multiplicative.ofAdd (Multiplicative.toAdd x *
      ((q h : Matrix (Fin 2) (Fin 2) F) 0 0 / (q h : Matrix (Fin 2) (Fin 2) F) 1 1))))
    rw [map_mul, map_mul, map_inv]
    apply mul_inv_eq_of_eq_mul
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    obtain ⟨h1, h2, h3, h4⟩ := hent x
    obtain ⟨k1, k2, k3, k4⟩ := hent (Multiplicative.ofAdd (Multiplicative.toAdd x *
      ((q h : Matrix (Fin 2) (Fin 2) F) 0 0 / (q h : Matrix (Fin 2) (Fin 2) F) 1 1)))
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        h1, h2, h3, h4, k1, k2, k3, k4, h01, h10, toAdd_ofAdd, zero_mul, mul_zero, add_zero,
        zero_add, one_mul, mul_one]
    field_simp
  have := DFunLike.congr_fun hαβ (Multiplicative.ofAdd t)
  exact this

end Abstract

section Place

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "Datum" => RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K)

/-- An element of the completion `K_v` at a finite place lies in `𝒪_v` exactly when its image in
`v.adicCompletion K` has norm at most one. -/
theorem mem_kpNumberFieldIntegralRings_inl_iff_norm_le_one (v : FinitePlace K)
    (x : placeCompletion K (.inl v)) :
    x ∈ O (.inl v) ↔ ‖finitePlaceCompletionRingEquiv v x‖ ≤ 1 := by
  have h₁ : ‖finitePlaceCompletionRingEquiv v x‖ ≤ 1 ↔
      finitePlaceCompletionRingEquiv v x ∈ v.adicCompletionIntegers K := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    exact Valued.toNormedField.norm_le_one_iff
  rw [h₁]
  exact ((finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
    ((finitePlaceCompletion_mem_integers_iff_norm_le_one (NumberField.HeightOneSpectrum.adicAbv K v)
      (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).trans
        (mem_kpNumberFieldIntegralRings_iff_norm v x).symm)).symm

/-- The adele supported at a finite place `v` with component `x` is the finite adele inclusion
of the image of `x` in `v.adicCompletion K`. -/
theorem kpAdeleSingle_inl_eq_finiteAdditiveInclusion (v : FinitePlace K)
    (x : placeCompletion K (.inl v)) :
    kpAdeleSingle (.inl v) x =
      finiteAdditiveInclusion K v (finitePlaceCompletionRingEquiv v x) := by
  classical
  apply Prod.ext
  · funext w
    change RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inl v) x (.inr w) = 0
    rw [RestrictedProduct.single_eq_of_ne _ _ (by simp)]
  · apply IsDedekindDomain.FiniteAdeleRing.ext K
    intro w
    change finitePlaceCompletionRingEquiv w
      (RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inl v) x (.inl w)) =
        Pi.single (M := FiniteCompletion K) v (finitePlaceCompletionRingEquiv v x) w
    by_cases h : w = v
    · subst w
      rw [RestrictedProduct.single_eq_same, Pi.single_eq_same]
    · rw [RestrictedProduct.single_eq_of_ne _ _ (Sum.inl_injective.ne h),
        Pi.single_eq_of_ne h]
      change (finitePlaceCompletionRingEquiv w)
        (0 : (NumberField.HeightOneSpectrum.adicAbv K w).Completion) = 0
      exact (finitePlaceCompletionRingEquiv w).map_zero

/-- An additive character of `K_v` with a self-dual Haar measure is nontrivial: otherwise the
annihilator of `𝒪_v` is all of `K_v`, which has infinite Haar measure. -/
theorem exists_ne_one_of_isKPRankTwoSelfDualHaar (v : FinitePlace K)
    {ψv : AddChar (placeCompletion K (.inl v)) Circle}
    {μ : @Measure (placeCompletion K (.inl v)) (borel (placeCompletion K (.inl v)))}
    (hμ : IsKPRankTwoSelfDualHaar v ψv μ) : ∃ x, ψv x ≠ 1 := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ : μ.IsAddHaarMeasure := hμ.1
  have _ : LocallyCompactSpace (placeCompletion K (.inl v)) :=
    (isCompact_kpNumberFieldIntegralRings_inl v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((isOpen_kpNumberFieldIntegralRings (.inl v)).mem_nhds (O (.inl v)).zero_mem)
  have _ : NoncompactSpace (placeCompletion K (.inl v)) := by
    refine ⟨fun hc => (finiteCompletion_noncompact (K := K) v).noncompact_univ ?_⟩
    have _ : CompactSpace (NumberField.HeightOneSpectrum.adicAbv K v).Completion :=
      isCompact_univ_iff.mp hc
    have _ := (finitePlaceCompletionContinuousMulEquiv v).toHomeomorph.compactSpace
    exact isCompact_univ
  have hset : {x : placeCompletion K (.inl v) | ∀ y ∈ O (.inl v), ψv (x * y) = 1} = Set.univ :=
    Set.eq_univ_of_forall fun x y _ => hne _
  have h := hμ.2
  rw [hset, measure_univ_of_isAddLeftInvariant] at h
  by_cases h0 : μ (O (.inl v) : Set (placeCompletion K (.inl v))) = 0
  · rw [h0, zero_mul] at h
    exact zero_ne_one h
  · rw [ENNReal.mul_top h0] at h
    exact ENNReal.top_ne_one h

/-- An element of the local unipotent lift of the rank-two example lies in the image of the
canonical upper-unipotent splitting. -/
theorem mem_kpLocalLiftedUnipotent_of_mem_kpRankTwoWhittakerLocalUnipotent (D : Datum)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (U : letI := D.adelicTopology
         UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {v : KTheory.NumberFieldPlace K} {y : (D.localCocycle v).Extension}
    (hy : y ∈ kpRankTwoWhittakerLocalUnipotent D U v) :
    y ∈ kpLocalLiftedUnipotent D hA v := by
  let _ := D.adelicTopology
  let _ := Classical.decEq (KTheory.NumberFieldPlace K)
  obtain ⟨X, hX⟩ := hy
  refine mem_kpLocalLiftedUnipotent_of_localEmbedding_eq D hA v (rfl : 1 + 1 = 2)
    (U.isUnipotentLift rfl) (X := X) ?_
  convert hX.symm using 3

/-- Theorem II.3.1 a) of *Metaplectic forms* at a single finite place `v` (p. 131): there is a
constant `c > 0`, equal to `1` when `v ∉ S`, such that the local Jacquet integral of any section
right invariant under the level at `v` vanishes at every `h` with diagonal projection
`diag(a, b)` and `|a / b|_v > c`. -/
theorem exists_kpRankTwoWhittakerLocalJacquetIntegral_eq_zero_at (D : Datum)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (U : letI := D.adelicTopology
         UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
    {𝔄 : Ideal (𝓞 K)} {S : Finset (FinitePlace K)} (h𝔄 : 𝔄 ≠ ⊥)
    (L : KPRankTwoWhittakerLevels D S)
    (hL : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)),
      x ∈ L.idealAt v ↔ ∃ a ∈ 𝔄, ∃ z : O (.inl v.val),
        (x : placeCompletion K (.inl v.val)) =
          algebraMap K (placeCompletion K (.inl v.val)) ((a : 𝓞 K) : K) * z)
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (u : ∀ v : FinitePlace K,
      Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
    (hu : ∀ (v : FinitePlace K) (x : Multiplicative (placeCompletion K (.inl v))),
      u v x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) ∧
        ((projection (D.localCocycle (.inl v)) (u v x) :
          RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1 = Multiplicative.toAdd x)
    {w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension}
    (hK : IsKPRankTwoKubotaLevel D L u w₀)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
    (hμ : ∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v))
    (v : FinitePlace K) :
    ∃ c : ℝ, 0 < c ∧ (v ∉ S → c = 1) ∧
      ∀ f₀ : (D.localCocycle (.inl v)).Extension → ℂ,
        IsRightInvariantUnder (KPRankTwoWhittakerLevels.localLevel D L v) f₀ →
      ∀ η w h : (D.localCocycle (.inl v)).Extension,
        ((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1 = 0 →
        ((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 1 0 = 0 →
        c < kpRankTwoLocalRootAbs D (.inl v) h →
        letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
        kpRankTwoWhittakerLocalJacquetIntegral (u v)
          (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) f₀ η w h = 0 := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a =>
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have huU (x : Multiplicative (placeCompletion K (.inl v))) :
      projection (D.localCocycle (.inl v)) (u v x) ∈
          GeneralLinear.upperUnipotent 2 (placeCompletion K (.inl v)) ∧
        ((projection (D.localCocycle (.inl v)) (u v x) :
          RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1 = Multiplicative.toAdd x := by
    obtain ⟨m, hm⟩ :=
      mem_kpLocalLiftedUnipotent_of_mem_kpRankTwoWhittakerLocalUnipotent D U hA (hu v x).1
    refine ⟨?_, (hu v x).2⟩
    rw [← hm, projection_kpLocalUpperUnipotentLift]
    exact m.property
  have hconj := conj_eq_of_projection_diagonal (projection (D.localCocycle (.inl v))) n
    (by
      rw [← map_natCast (algebraMap K (placeCompletion K (.inl v))) n]
      exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))
    (D.localCocycle (.inl v)).ker_projection_le_center
    ((D.localCocycle (.inl v)).ker_projection_pow n hA) (u v) huU
  have hvan : ∀ f₀ : (D.localCocycle (.inl v)).Extension → ℂ,
      IsRightInvariantUnder (KPRankTwoWhittakerLevels.localLevel D L v) f₀ →
      ∀ η w h : (D.localCocycle (.inl v)).Extension,
        ((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1 = 0 →
        ((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 1 0 = 0 →
      ∀ t : placeCompletion K (.inl v),
        u v (Multiplicative.ofAdd t) ∈ KPRankTwoWhittakerLevels.localLevel D L v →
        ψ.compAddMonoidHom (kpAdeleSingle (.inl v)) (t *
          (((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
            Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 0 /
          ((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
            Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 1 1)) ≠ 1 →
        kpRankTwoWhittakerLocalJacquetIntegral (u v)
          (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) f₀ η w h = 0 := by
    intro f₀ hf η w h h01 h10 t ht hψt
    have _ : (μ v).IsAddHaarMeasure := (hμ v).1
    refine kpRankTwoWhittakerLocalJacquetIntegral_eq_zero_of_shift _ _ _ _ _ _ _ hψt
      fun x => ?_
    rw [ofAdd_add, map_mul, ← hconj h h01 h10 t,
      show η * w * (u v (Multiplicative.ofAdd x) * (h * u v (Multiplicative.ofAdd t) * h⁻¹)) * h =
        η * w * u v (Multiplicative.ofAdd x) * h * u v (Multiplicative.ofAdd t) by group]
    exact hf _ ht _
  by_cases hv : v ∈ S
  · obtain ⟨α, hα, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔄
    obtain ⟨x₀, hx₀⟩ := exists_ne_one_of_isKPRankTwoSelfDualHaar v (hμ v)
    let e : placeCompletion K (.inl v) ≃+* FiniteCompletion K v := finitePlaceCompletionRingEquiv v
    set ā := algebraMap K (placeCompletion K (.inl v)) ((α : 𝓞 K) : K)
    have hā : ā ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap K _).injective]
      exact_mod_cast hα0
    have hx₀0 : x₀ ≠ 0 := by
      rintro rfl
      exact hx₀ (AddChar.map_zero_eq_one _)
    have heā : 0 < ‖e ā‖ := norm_pos_iff.mpr ((map_ne_zero e).mpr hā)
    have hex₀ : 0 < ‖e x₀‖ := norm_pos_iff.mpr ((map_ne_zero e).mpr hx₀0)
    refine ⟨max (‖e x₀‖ / ‖e ā‖) ‖e x₀‖, lt_max_of_lt_right hex₀, fun h => absurd hv h, ?_⟩
    intro f₀ hf η w h h01 h10 hc
    set r := ((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
        Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 0 /
      ((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
        Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 1 1 with hr_def
    have hr : max (‖e x₀‖ / ‖e ā‖) ‖e x₀‖ < ‖e r‖ := hc
    have her : 0 < ‖e r‖ := lt_trans (lt_max_of_lt_right hex₀) hr
    have hr0 : r ≠ 0 := by
      rintro h0
      rw [h0, map_zero, norm_zero] at her
      exact lt_irrefl _ her
    have htO : x₀ / r ∈ O (.inl v) := by
      rw [mem_kpNumberFieldIntegralRings_inl_iff_norm_le_one]
      change ‖e (x₀ / r)‖ ≤ 1
      rw [map_div₀, norm_div,
        div_le_one her]
      exact (le_max_right _ _).trans hr.le
    have hzO : x₀ / (ā * r) ∈ O (.inl v) := by
      rw [mem_kpNumberFieldIntegralRings_inl_iff_norm_le_one]
      change ‖e (x₀ / (ā * r))‖ ≤ 1
      rw [map_div₀, map_mul, norm_div,
        norm_mul, div_le_one (mul_pos heā her)]
      have h₁ := (le_max_left _ _).trans hr.le
      rwa [div_le_iff₀ heā, mul_comm] at h₁
    have htI : (⟨x₀ / r, htO⟩ : O (.inl v)) ∈ L.idealAt ⟨v, hv⟩ :=
      (hL ⟨v, hv⟩ _).mpr ⟨α, hα, ⟨x₀ / (ā * r), hzO⟩, by
        change x₀ / r = ā * (x₀ / (ā * r))
        field_simp⟩
    have hlev : u v (Multiplicative.ofAdd (x₀ / r)) ∈
        KPRankTwoWhittakerLevels.localLevel D L v := by
      simp only [KPRankTwoWhittakerLevels.localLevel, hv, ↓reduceDIte]
      exact ((hK ⟨v, hv⟩).1 _ htI).1
    refine hvan f₀ hf η w h h01 h10 (x₀ / r) hlev ?_
    rw [← hr_def, div_mul_cancel₀ x₀ hr0]
    exact hx₀
  · refine ⟨1, one_pos, fun _ => rfl, ?_⟩
    intro f₀ hf η w h h01 h10 hc
    let e : placeCompletion K (.inl v) ≃+* FiniteCompletion K v := finitePlaceCompletionRingEquiv v
    set r := ((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
        Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 0 /
      ((projection (D.localCocycle (.inl v)) h : RationalGL (placeCompletion K (.inl v)) 2) :
        Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 1 1 with hr_def
    have hr : 1 < ‖e r‖ := hc
    have hnot : e r ∉ v.adicCompletionIntegers K := by
      intro hmem
      rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
        ← Valued.toNormedField.norm_le_one_iff] at hmem
      exact absurd hmem (not_le.mpr hr)
    obtain ⟨y, hy⟩ : ∃ y : v.adicCompletionIntegers K,
        ψ (finiteAdditiveInclusion K v (e r * y)) ≠ 1 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hnot ((hψ.2.2.2 v hv (e r)).mp hcon)
    have htO : e.symm y ∈ O (.inl v) := by
      rw [mem_kpNumberFieldIntegralRings_inl_iff_norm_le_one]
      change ‖e (e.symm y)‖ ≤ 1
      rw [RingEquiv.apply_symm_apply]
      have hy' := y.property
      rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
        ← Valued.toNormedField.norm_le_one_iff] at hy'
      exact hy'
    have htame := L.tameAway v hv
    have hlev : u v (Multiplicative.ofAdd (e.symm y)) ∈
        KPRankTwoWhittakerLevels.localLevel D L v := by
      simp only [KPRankTwoWhittakerLevels.localLevel, hv, ↓reduceDIte]
      obtain ⟨m, hm⟩ := mem_kpLocalLiftedUnipotent_of_mem_kpRankTwoWhittakerLocalUnipotent D U hA
        (hu v (Multiplicative.ofAdd (e.symm y))).1
      rw [← hm]
      refine kpLocalUpperUnipotentLift_mem_liftedLevel D hA (.inl v) htame m ?_
      have hmv : m.val = projection (D.localCocycle (.inl v))
          (u v (Multiplicative.ofAdd (e.symm y))) := by
        rw [← hm, projection_kpLocalUpperUnipotentLift]
      have hminv : m.val⁻¹ = projection (D.localCocycle (.inl v))
          (u v (Multiplicative.ofAdd (-(e.symm y)))) := by
        rw [hmv, ofAdd_neg, map_inv, map_inv]
      simp only [adelicTameLinearLevel, htame, ↓reduceIte, GeneralLinearGroup.mem_integralSubgroup]
      refine ⟨upperUnipotent_two_entry_mem _ m.property ?_,
        upperUnipotent_two_entry_mem _ (inv_mem m.property) ?_⟩
      · rw [hmv, (hu v _).2]
        exact htO
      · rw [hminv, (hu v _).2]
        exact neg_mem htO
    refine hvan f₀ hf η w h h01 h10 (e.symm y) hlev ?_
    rw [← hr_def, AddChar.compAddMonoidHom_apply, kpAdeleSingle_inl_eq_finiteAdditiveInclusion]
    change ψ (finiteAdditiveInclusion K v (e (e.symm y * r))) ≠ 1
    rw [map_mul, RingEquiv.apply_symm_apply, mul_comm]
    exact hy

/-- The local components of a family of local covers lying over the covered adelic torus have
diagonal projections. -/
theorem projection_apply_ne_of_coverMap_mem_kpAdelicTorusPreimage (D : Datum)
    (x : D.RestrictedLocalCovers) (h : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D)
    (hx : D.coverMap x = h.val) (v : KTheory.NumberFieldPlace K) {i j : Fin 2} (hij : i ≠ j) :
    ((projection (D.localCocycle v) (x v) : RationalGL (placeCompletion K v) 2) :
      Matrix (Fin 2) (Fin 2) (placeCompletion K v)) i j = 0 := by
  obtain ⟨d, hd⟩ := h.property
  have hev := kpAdelicGLEval_projection_coverMap (D := D) x v
  rw [hx, ← hd] at hev
  change (((x v).right : RationalGL (placeCompletion K v) 2) :
    Matrix (Fin 2) (Fin 2) (placeCompletion K v)) i j = 0
  rw [← hev, kpAdelicGLEval_apply_val, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
    Matrix.diagonal_apply_ne _ hij, map_zero]

/-- The finite root norm `|a / b|_v` of a covered adelic torus element is the local root
absolute value of the component at `v` of any family of local covers lying over it. -/
theorem kpRankTwoFiniteRootNorm_eq_kpRankTwoLocalRootAbs (D : Datum)
    (x : D.RestrictedLocalCovers) (h : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D)
    (hx : D.coverMap x = h.val) (v : FinitePlace K) :
    kpRankTwoFiniteRootNorm D h v = kpRankTwoLocalRootAbs D (.inl v) (x (.inl v)) := by
  have hev := kpAdelicGLEval_projection_coverMap (D := D) x (.inl v)
  rw [hx] at hev
  let e : placeCompletion K (.inl v) ≃+* FiniteCompletion K v := finitePlaceCompletionRingEquiv v
  have hentry : ∀ i j : Fin 2,
      (AdelicGL.finite K 2 (kpNumberFieldAdelicProjection D h.val)) i j v = e ((((x (.inl v)).right : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) i j) := by
    intro i j
    rw [← hev]
    change _ = e ((finitePlaceCompletionRingEquiv v).symm
      ((AdelicGL.finite K 2 (kpNumberFieldAdelicProjection D h.val)) i j v))
    exact (e.apply_symm_apply _).symm
  change ‖(AdelicGL.finite K 2 (kpNumberFieldAdelicProjection D h.val)) 0 0 v /
    (AdelicGL.finite K 2 (kpNumberFieldAdelicProjection D h.val)) 1 1 v‖ =
    ‖e ((((x (.inl v)).right : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 0 /
        (((x (.inl v)).right : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 1 1)‖
  rw [hentry 0 0, hentry 1 1, map_div₀]

/-- Theorem II.3.1 a) of *Metaplectic forms* for the local Jacquet integrals (p. 131): there are
constants `c' v > 0`, equal to `1` for `v ∉ S`, such that whenever a covered adelic torus element
`h` has `|a / b|_v > c' v`, the local Jacquet integral at `v` of every section right invariant
under the level at `v`, translated by the `v`-component of any family of local covers lying over
`h`, vanishes. -/
theorem exists_kpRankTwoWhittakerLocalJacquetIntegral_eq_zero (D : Datum)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (U : letI := D.adelicTopology
         UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
    {𝔄 : Ideal (𝓞 K)} {S : Finset (FinitePlace K)} (h𝔄 : 𝔄 ≠ ⊥)
    (L : KPRankTwoWhittakerLevels D S)
    (hL : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)),
      x ∈ L.idealAt v ↔ ∃ a ∈ 𝔄, ∃ z : O (.inl v.val),
        (x : placeCompletion K (.inl v.val)) =
          algebraMap K (placeCompletion K (.inl v.val)) ((a : 𝓞 K) : K) * z)
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (u : ∀ v : FinitePlace K,
      Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
    (hu : ∀ (v : FinitePlace K) (x : Multiplicative (placeCompletion K (.inl v))),
      u v x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) ∧
        ((projection (D.localCocycle (.inl v)) (u v x) :
          RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1 = Multiplicative.toAdd x)
    {w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension}
    (hK : IsKPRankTwoKubotaLevel D L u w₀)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
    (hμ : ∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v)) :
    ∃ c' : FinitePlace K → ℝ, (∀ v, 0 < c' v) ∧ (∀ v ∉ S, c' v = 1) ∧
      ∀ (x : D.RestrictedLocalCovers) (h : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D),
        D.coverMap x = h.val → ∀ v, c' v < kpRankTwoFiniteRootNorm D h v →
      ∀ f₀ : (D.localCocycle (.inl v)).Extension → ℂ,
        IsRightInvariantUnder (KPRankTwoWhittakerLevels.localLevel D L v) f₀ →
      ∀ η w : (D.localCocycle (.inl v)).Extension,
        letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
        kpRankTwoWhittakerLocalJacquetIntegral (u v)
          (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) f₀ η w (x (.inl v)) = 0 := by
  choose c hc0 hc1 hc using fun v => exists_kpRankTwoWhittakerLocalJacquetIntegral_eq_zero_at
    D U h𝔄 L hL hψ u hu hK μ hμ v
  refine ⟨c, hc0, hc1, fun x h hx v hv f₀ hf η w => ?_⟩
  rw [kpRankTwoFiniteRootNorm_eq_kpRankTwoLocalRootAbs D x h hx v] at hv
  exact hc v f₀ hf η w (x (.inl v))
    (projection_apply_ne_of_coverMap_mem_kpAdelicTorusPreimage D x h hx _ (by decide))
    (projection_apply_ne_of_coverMap_mem_kpAdelicTorusPreimage D x h hx _ (by decide)) hv

end Place

section Coefficient

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]

/-- The finite Whittaker coefficient vanishes when, at some finite place, all of its local
factors vanish. -/
theorem kpRankTwoFiniteWhittakerCoefficient_eq_zero_of_eq_zero
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    (σ : {lift : RationalGL K 2 →* D.cocycle.Extension //
      ∀ γ, kpNumberFieldAdelicProjection D (lift γ) = AdelicGL.rational K 2 γ})
    (χ : HeckeCharacter K) (infiniteWeight : (Fin 2 → Kˣ) → ℂ)
    (localIntegral : (Fin 2 → Kˣ) → FinitePlace K → ℂ) (v : FinitePlace K)
    (hv : ∀ γ, localIntegral γ v = 0) :
    kpRankTwoFiniteWhittakerCoefficient D σ χ infiniteWeight localIntegral = 0 := by
  have hterm : ∀ q : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ.val,
      infiniteWeight q.out * ∏' w, localIntegral q.out w = 0 := fun q => by
    rw [tprod_of_exists_eq_zero ⟨v, hv _⟩, mul_zero]
  simp only [kpRankTwoFiniteWhittakerCoefficient, hterm, tsum_zero, mul_zero]

end Coefficient

end Langlands.KazhdanPatterson
