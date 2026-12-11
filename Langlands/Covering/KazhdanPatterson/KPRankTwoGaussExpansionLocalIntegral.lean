import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalSections
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionPlaceField

/-! # The local Jacquet integrals of the rank-two Whittaker calculation outside `S` -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)
open GlobalClassFieldTheory.Reciprocity
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  (S : Finset (FinitePlace K)) (L : KPRankTwoWhittakerLevels D S)
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤
    borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ) (ε : rootsOfUnity n K →* ℂˣ)
  (F : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ)
  (hε : ∀ (a : rootsOfUnity n K)
      (h : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S), ωStar ⟨_, h⟩ = ε a)
  (hFtorus : ∀ (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
    x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
      F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x * F (.inl v) g)
  (hFright : ∀ v : FinitePlace K, IsRightInvariantUnder
    (KPRankTwoWhittakerLevels.localLevel D L v) (F (.inl v)))
  (u : ∀ v : FinitePlace K,
    Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
  (hu : ∀ v x, projection (D.localCocycle (.inl v)) (u v x) =
    transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
  (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
  (hw₀ : ∀ v, projection (D.localCocycle (.inl v)) (w₀ v) =
    GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)
  (hFunip : ∀ v x g, F (.inl v) (u v x * g) = F (.inl v) g)

section Shells

include hε hFtorus hFright hu hw₀ hFunip in
/-- Outside `S`, on a shell of order `k < l`, the function `x ↦ F(g w₀ u(x r))` with
`ord r = -l` is invariant under translation by the lattice of order `k + 1`, as soon as `g`
commutes with the lifts of the principal units. -/
theorem section_shell_invariant (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    {v : FinitePlace K} (hv : v ∉ S) (hw₀L : w₀ v ∈ D.liftedLevel (.inl v))
    {g : (D.localCocycle (.inl v)).Extension} {s : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hg : projection (D.localCocycle (.inl v)) g = diagonalMatrixUnits _ s)
    (hcomm : ∀ b : (placeCompletion K (.inl v))ˣ,
      0 < FML.ord (placeCompletion K (.inl v))
        ((b : placeCompletion K (.inl v)) - 1) →
      ⁅g, sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ = 1)
    {r : placeCompletion K (.inl v)} {l : ℤ}
    (hr : FML.ord (placeCompletion K (.inl v)) r = ((-l : ℤ) : WithTop ℤ))
    {k : ℤ} (hkl : k < l) {x : placeCompletion K (.inl v)} (hx : x ∈ ordShell k)
    {w : placeCompletion K (.inl v)}
    (hw : w ∈ FML.lattice (placeCompletion K (.inl v)) (k + 1)) :
    F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd ((x + w) * r))) =
      F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r))) := by
  have hx' : FML.ord (placeCompletion K (.inl v)) x = ((k : ℤ) : WithTop ℤ) := hx
  have hx0 : x ≠ 0 := ne_zero_of_mem_ordShell hx
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [FML.ord_zero] at hr
    exact WithTop.top_ne_coe hr
  have hw' : ((k + 1 : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) w := hw
  -- the parameter `z = x r` and its unit
  obtain ⟨z, hzdef⟩ : ∃ z : placeCompletion K (.inl v), z = x * r := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by rw [hzdef]; exact mul_ne_zero hx0 hr0
  have hzord : FML.ord (placeCompletion K (.inl v)) z = ((k - l : ℤ) : WithTop ℤ) := by
    rw [hzdef]
    rw [FML.ord_mul, hx', hr, ← WithTop.coe_add]
    congr 1
  -- the principal unit `b = 1 + w / x`
  obtain ⟨b, hbdef⟩ : ∃ b : placeCompletion K (.inl v), b = 1 + w / x := ⟨_, rfl⟩
  have hwx : 0 < FML.ord (placeCompletion K (.inl v)) (w / x) := by
    by_cases hw0 : w = 0
    · rw [hw0, zero_div, FML.ord_zero]
      exact WithTop.coe_lt_top 0
    · obtain ⟨a, ha⟩ : ∃ a : ℤ, FML.ord (placeCompletion K (.inl v)) w = ((a : ℤ) : WithTop ℤ) := by
        have hne : FML.ord (placeCompletion K (.inl v)) w ≠ ⊤ := (FML.ord_ne_top_iff (placeCompletion K (.inl v))).mpr hw0
        exact WithTop.ne_top_iff_exists.mp hne |>.imp fun a ha => ha.symm
      rw [div_eq_mul_inv, FML.ord_mul, (FML.ord (placeCompletion K (.inl v))).map_inv, hx', ha]
      rw [ha] at hw'
      have hka : k + 1 ≤ a := WithTop.coe_le_coe.mp hw'
      change ((0 : ℤ) : WithTop ℤ) < ((a : ℤ) : WithTop ℤ) + -((k : ℤ) : WithTop ℤ)
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, WithTop.coe_lt_coe]
      omega
  have hbord : FML.ord (placeCompletion K (.inl v)) b = 0 := by rw [hbdef]; exact ord_one_add_eq_zero hwx
  have hb0 : b ≠ 0 := by
    rintro h0
    rw [h0, FML.ord_zero] at hbord
    exact WithTop.top_ne_coe hbord
  set zu := Units.mk0 z hz0
  set bu := Units.mk0 b hb0
  have hbU : bu ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units :=
    (mem_units_iff_ord' v bu).mpr hbord
  have hzinv : ∀ c : (placeCompletion K (.inl v))ˣ, FML.ord (placeCompletion K (.inl v)) (c : placeCompletion K (.inl v)) = 0 →
      (((zu * c)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) ∈
        kpNumberFieldIntegralRings (.inl v) := by
    intro c hc
    refine (mem_integralRing_iff_ord' v _).mpr ?_
    rw [Units.val_inv_eq_inv_val, Units.val_mul, (FML.ord (placeCompletion K (.inl v))).map_inv, FML.ord_mul]
    change 0 ≤ -(FML.ord (placeCompletion K (.inl v)) z + FML.ord (placeCompletion K (.inl v)) (c : placeCompletion K (.inl v)))
    rw [hzord, hc, add_zero, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
    exact WithTop.coe_le_coe.mpr (by omega)
  have h1 : x * r = ((zu * 1 : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) := by
    rw [mul_one]
    exact hzdef.symm
  have h2 : (x + w) * r = ((zu * bu : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) := by
    change (x + w) * r = z * b
    rw [hzdef, hbdef]
    field_simp
  have hone : FML.ord (placeCompletion K (.inl v)) ((1 : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) = 0 :=
    FML.ord_one (placeCompletion K (.inl v))
  rw [h1, h2, section_weyl_upper_of_nonintegral D S L F hFright u hu w₀ hw₀ hFunip hv hg _
      (hzinv bu hbord),
    section_weyl_upper_of_nonintegral D S L F hFright u hu w₀ hw₀ hFunip hv hg _ (hzinv 1 hone),
    mul_one]
  have hζ : ⁅g, sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![bu⁻¹, 1])⁆ =
      inl _ 1 := by
    rw [map_one]
    refine hcomm bu ?_
    change 0 < FML.ord (placeCompletion K (.inl v)) (b - 1)
    rw [hbdef, add_sub_cancel_left]
    exact hwx
  rw [section_weyl_shift D S L hB ωStar ε F hε hFtorus hFright u hu w₀ hw₀ hL hv hw₀L zu hbU hζ,
    map_one, Units.val_one, one_mul]

end Shells

section Integral

variable (ψ : AddChar (Adeles K) Circle)

include hε hFtorus hFright hu hw₀ hFunip in
/-- **The local Jacquet integral outside `S`.** For `h` over `diag(t₀, t₁)` with
`ord (t₀ / t₁) = l` and `g = η · w₀ h w₀⁻¹` over the diagonal torus and commuting with the lifts of
the principal units, the local integral is `F(g)` times the volume of the lattice of order `l`
(when `l ≥ 0`) plus the integrals of `ψ(-x) F(g w₀ u(x t₁ / t₀))` over the shells of orders
`-1, …, l - 1`, provided the shell integrals of the absolute value are summable. -/
theorem jacquetIntegral_eq_shells (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    {v : FinitePlace K} (hv : v ∉ S) (hw₀L : w₀ v ∈ D.liftedLevel (.inl v))
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    [MeasurableSpace (placeCompletion K (.inl v))] [BorelSpace (placeCompletion K (.inl v))]
    (μ : Measure (placeCompletion K (.inl v))) [μ.IsAddHaarMeasure]
    (η h g : (D.localCocycle (.inl v)).Extension) (hηg : η * (w₀ v * h * (w₀ v)⁻¹) = g)
    {t s : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hh : projection (D.localCocycle (.inl v)) h = diagonalMatrixUnits _ t)
    (hg : projection (D.localCocycle (.inl v)) g = diagonalMatrixUnits _ s)
    {l : ℤ} (hl : FML.ord (placeCompletion K (.inl v))
      ((t 1 : placeCompletion K (.inl v)) * (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) :
        placeCompletion K (.inl v))) = ((-l : ℤ) : WithTop ℤ))
    (hcomm : ∀ b : (placeCompletion K (.inl v))ˣ,
      0 < FML.ord (placeCompletion K (.inl v)) ((b : placeCompletion K (.inl v)) - 1) →
      ⁅g, sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ = 1)
    (hsum : Summable fun m : ℕ => ∫ x in ordShell (l - 1 - m),
      ‖F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * ((t 1 : placeCompletion K (.inl v)) *
        (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v))))))‖ ∂μ) :
    kpRankTwoWhittakerLocalJacquetIntegral (u v) (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) μ
        (F (.inl v)) η (w₀ v) h =
      (if 0 ≤ l then F (.inl v) g * μ.real (FML.lattice (placeCompletion K (.inl v)) l : Set _)
        else 0) +
      ∑ m ∈ Finset.range (l + 1).toNat, ∫ x in ordShell (l - 1 - m),
        localAddChar ψ v (-x) * F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd
          (x * ((t 1 : placeCompletion K (.inl v)) *
            (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)))))) ∂μ := by
  obtain ⟨r, hrdef⟩ : ∃ r : placeCompletion K (.inl v), r = (t 1 : placeCompletion K (.inl v)) *
      (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) := ⟨_, rfl⟩
  rw [← hrdef] at hl hsum ⊢
  obtain ⟨y₀, hy₀, hψy₀⟩ := exists_localAddChar_ne_one v ψ hψ hv
  have hint : ∀ x : placeCompletion K (.inl v),
      ((ψ.compAddMonoidHom (kpAdeleSingle (.inl v)) (-x) : Circle) : ℂ) *
          F (.inl v) (η * w₀ v * u v (Multiplicative.ofAdd x) * h) =
        localAddChar ψ v (-x) * F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r))) := by
    intro x
    rw [jacquet_integrand_eq D u hu w₀ η h hh x, hηg, mul_assoc x, ← hrdef]
    rfl
  have hΦ0 : ∀ x ∈ FML.lattice (placeCompletion K (.inl v)) l,
      F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r))) = F (.inl v) g := by
    intro x hx
    refine section_weyl_upper_of_integral D S L F hFright u hu w₀ hv hw₀L g
      ((mem_integralRing_iff_ord' v _).mpr ?_)
    rw [FML.ord_mul, hl]
    have hx' : ((l : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) x := hx
    calc (0 : WithTop ℤ) = ((l : ℤ) : WithTop ℤ) + ((-l : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add, add_neg_cancel]; rfl
      _ ≤ _ := add_le_add_left hx' _
  have hΦk : ∀ k < l, ∀ x ∈ ordShell k, ∀ w ∈ FML.lattice (placeCompletion K (.inl v)) (k + 1),
      F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd ((x + w) * r))) =
        F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r))) :=
    fun k hkl x hx w hw => section_shell_invariant D S L hB ωStar ε F hε hFtorus hFright u hu w₀
      hw₀ hFunip hL hv hw₀L hg hcomm hl hkl hx hw
  have key := (integrable_and_integral_eq_of_shells μ (localAddChar ψ v) (norm_localAddChar v ψ)
    (fun z hz => localAddChar_eq_one v ψ hψ hv hz) hy₀ hψy₀
    (fun x => F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r)))) l (F (.inl v) g)
    hΦ0 hΦk hsum).2
  unfold kpRankTwoWhittakerLocalJacquetIntegral
  rw [← key]
  exact integral_congr_ae (Filter.Eventually.of_forall hint)

include hu hw₀ hFright hFunip in
/-- **Summability of the shell integrals.** If on each shell `ord z = -j` the section at
`g W(-z⁻¹) w₀` is bounded by `N j`, with `∑ q^j N j` finite, then the shell integrals of the
absolute value of `x ↦ F(g w₀ u(x r))` are summable. -/
theorem summable_shell_norm {v : FinitePlace K} (hv : v ∉ S)
    [MeasurableSpace (placeCompletion K (.inl v))] [BorelSpace (placeCompletion K (.inl v))]
    (μ : Measure (placeCompletion K (.inl v))) [μ.IsAddHaarMeasure]
    {g : (D.localCocycle (.inl v)).Extension} {s : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hg : projection (D.localCocycle (.inl v)) g = diagonalMatrixUnits _ s)
    {r : placeCompletion K (.inl v)} {l : ℤ}
    (hr : FML.ord (placeCompletion K (.inl v)) r = ((-l : ℤ) : WithTop ℤ))
    (N : ℕ → ℝ) (hN0 : ∀ j, 0 ≤ N j)
    (hN : ∀ j : ℕ, 1 ≤ j → ∀ z : (placeCompletion K (.inl v))ˣ,
      FML.ord (placeCompletion K (.inl v)) (z : placeCompletion K (.inl v)) =
        ((-(j : ℤ) : ℤ) : WithTop ℤ) →
      ‖F (.inl v) (g * (weylWord (D.localCocycle (.inl v)) n (-z⁻¹) * w₀ v))‖ ≤ N j)
    (hNs : Summable fun j : ℕ =>
      (LocalField.residueCardinality (placeCompletion K (.inl v)) : ℝ) ^ j * N j) :
    Summable fun m : ℕ => ∫ x in ordShell (l - 1 - m),
      ‖F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r)))‖ ∂μ := by
  set q := (LocalField.residueCardinality (placeCompletion K (.inl v)) : ℝ)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [FML.ord_zero] at hr
    exact WithTop.top_ne_coe hr
  have hbound : ∀ m : ℕ, ∫ x in ordShell (l - 1 - m),
      ‖F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r)))‖ ∂μ ≤
        (q ^ (m + 1) * N (m + 1)) *
          μ.real (FML.lattice (placeCompletion K (.inl v)) l : Set _) := by
    intro m
    have hle : ∀ x ∈ ordShell (l - 1 - m),
        ‖‖F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r)))‖‖ ≤ N (m + 1) := by
      intro x hx
      have hx' : FML.ord (placeCompletion K (.inl v)) x = ((l - 1 - m : ℤ) : WithTop ℤ) := hx
      have hz0 : x * r ≠ 0 := mul_ne_zero (ne_zero_of_mem_ordShell hx) hr0
      set zu := Units.mk0 (x * r) hz0
      have hzord : FML.ord (placeCompletion K (.inl v)) (zu : placeCompletion K (.inl v)) =
          ((-((m + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
        change FML.ord _ (x * r) = _
        rw [FML.ord_mul, hx', hr, ← WithTop.coe_add]
        congr 1
        push_cast
        ring
      have hzinv : (((zu⁻¹ : (placeCompletion K (.inl v))ˣ)) : placeCompletion K (.inl v)) ∈
          kpNumberFieldIntegralRings (.inl v) := by
        refine (mem_integralRing_iff_ord' v _).mpr ?_
        rw [Units.val_inv_eq_inv_val, (FML.ord _).map_inv, hzord,
          ← WithTop.LinearOrderedAddCommGroup.coe_neg]
        exact WithTop.coe_le_coe.mpr (by omega)
      rw [norm_norm, show x * r = (zu : placeCompletion K (.inl v)) from rfl,
        section_weyl_upper_of_nonintegral D S L F hFright u hu w₀ hw₀ hFunip hv hg zu hzinv]
      exact hN (m + 1) (by omega) zu hzord
    have hshell : μ (ordShell (l - 1 - m) : Set (placeCompletion K (.inl v))) < ⊤ :=
      (isCompact_ordShell _).measure_lt_top
    have h1 := norm_setIntegral_le_of_norm_le_const hshell hle
    rw [Real.norm_of_nonneg (setIntegral_nonneg (measurableSet_ordShell _)
      fun _ _ => norm_nonneg _)] at h1
    have hlat : μ.real (ordShell (l - 1 - m) : Set (placeCompletion K (.inl v))) ≤
        μ.real (FML.lattice (placeCompletion K (.inl v)) (l - 1 - m) : Set _) := by
      refine measureReal_mono ?_ (isCompact_lattice _).measure_lt_top.ne
      rw [ordShell_eq_diff]
      exact Set.sdiff_subset
    have hvol := measureReal_lattice μ (l - 1 - m) l
    rw [show l - (l - 1 - (m : ℤ)) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at hvol
    calc _ ≤ N (m + 1) * μ.real (ordShell (l - 1 - m) : Set (placeCompletion K (.inl v))) := h1
      _ ≤ N (m + 1) * μ.real (FML.lattice (placeCompletion K (.inl v)) (l - 1 - m) : Set _) :=
          mul_le_mul_of_nonneg_left hlat (hN0 _)
      _ = _ := by rw [hvol]; ring
  refine Summable.of_nonneg_of_le (fun m => setIntegral_nonneg (measurableSet_ordShell _)
    fun _ _ => norm_nonneg _) hbound ?_
  exact ((summable_nat_add_iff 1).mpr hNs).mul_right _

include hε hFtorus hFright hu hw₀ hFunip in
/-- **The local Jacquet integral outside `S` as a sum of pieces.** For `h` over `diag(t₀, t₁)` with
`ord (t₀ / t₁) = l` and `g = η · w₀ h w₀⁻¹` over the diagonal torus and commuting with the lifts of
the principal units, the local integral is `F(g)` times the volume of the lattice of order `l`
(when `l ≥ 0`) plus the integrals of `ψ(-x) F(g w₀ u(x t₁ / t₀))` over the shells of orders
`-1, …, l - 1`, provided the shell integrals of the absolute value are summable. -/
theorem jacquetIntegral_eq_tsum (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    {v : FinitePlace K} (hv : v ∉ S) (hw₀L : w₀ v ∈ D.liftedLevel (.inl v))
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    [MeasurableSpace (placeCompletion K (.inl v))] [BorelSpace (placeCompletion K (.inl v))]
    (μ : Measure (placeCompletion K (.inl v))) [μ.IsAddHaarMeasure]
    (η h g : (D.localCocycle (.inl v)).Extension) (hηg : η * (w₀ v * h * (w₀ v)⁻¹) = g)
    {t s : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hh : projection (D.localCocycle (.inl v)) h = diagonalMatrixUnits _ t)
    (hg : projection (D.localCocycle (.inl v)) g = diagonalMatrixUnits _ s)
    {l : ℤ} (hl : FML.ord (placeCompletion K (.inl v))
      ((t 1 : placeCompletion K (.inl v)) * (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) :
        placeCompletion K (.inl v))) = ((-l : ℤ) : WithTop ℤ))
    (hcomm : ∀ b : (placeCompletion K (.inl v))ˣ,
      0 < FML.ord (placeCompletion K (.inl v)) ((b : placeCompletion K (.inl v)) - 1) →
      ⁅g, sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ = 1)
    (hsum : Summable fun m : ℕ => ∫ x in ordShell (l - 1 - m),
      ‖F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * ((t 1 : placeCompletion K (.inl v)) *
        (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v))))))‖ ∂μ) :
    kpRankTwoWhittakerLocalJacquetIntegral (u v) (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) μ
        (F (.inl v)) η (w₀ v) h =
      ∑' k : ℤ, shellPiece μ (fun x => localAddChar ψ v (-x) * F (.inl v) (g * w₀ v *
        u v (Multiplicative.ofAdd (x * ((t 1 : placeCompletion K (.inl v)) *
          (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v))))))) (F (.inl v) g) l k := by
  obtain ⟨r, hrdef⟩ : ∃ r : placeCompletion K (.inl v), r = (t 1 : placeCompletion K (.inl v)) *
      (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) := ⟨_, rfl⟩
  rw [← hrdef] at hl hsum ⊢
  obtain ⟨y₀, hy₀, hψy₀⟩ := exists_localAddChar_ne_one v ψ hψ hv
  have hint : ∀ x : placeCompletion K (.inl v),
      ((ψ.compAddMonoidHom (kpAdeleSingle (.inl v)) (-x) : Circle) : ℂ) *
          F (.inl v) (η * w₀ v * u v (Multiplicative.ofAdd x) * h) =
        localAddChar ψ v (-x) * F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r))) := by
    intro x
    rw [jacquet_integrand_eq D u hu w₀ η h hh x, hηg, mul_assoc x, ← hrdef]
    rfl
  have hΦ0 : ∀ x ∈ FML.lattice (placeCompletion K (.inl v)) l,
      F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r))) = F (.inl v) g := by
    intro x hx
    refine section_weyl_upper_of_integral D S L F hFright u hu w₀ hv hw₀L g
      ((mem_integralRing_iff_ord' v _).mpr ?_)
    rw [FML.ord_mul, hl]
    have hx' : ((l : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) x := hx
    calc (0 : WithTop ℤ) = ((l : ℤ) : WithTop ℤ) + ((-l : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add, add_neg_cancel]; rfl
      _ ≤ _ := add_le_add_left hx' _
  have hΦk : ∀ k < l, ∀ x ∈ ordShell k, ∀ w ∈ FML.lattice (placeCompletion K (.inl v)) (k + 1),
      F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd ((x + w) * r))) =
        F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r))) :=
    fun k hkl x hx w hw => section_shell_invariant D S L hB ωStar ε F hε hFtorus hFright u hu w₀
      hw₀ hFunip hL hv hw₀L hg hcomm hl hkl hx hw
  have key := integral_eq_tsum_shellPiece μ (localAddChar ψ v) (norm_localAddChar v ψ)
    (fun z hz => localAddChar_eq_one v ψ hψ hv hz) hy₀ hψy₀
    (fun x => F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd (x * r)))) l (F (.inl v) g)
    hΦ0 hΦk hsum
  unfold kpRankTwoWhittakerLocalJacquetIntegral
  rw [← key]
  exact integral_congr_ae (Filter.Eventually.of_forall hint)

end Integral

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
