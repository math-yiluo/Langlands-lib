import Langlands.Stabilization.Ordinary.Spectral.NormOneSquare

/-! # Closure of ordinary norm-one Hecke tests under translated squares -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CompactlySupported ComplexConjugate Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

namespace NormOneSquareProof

section FiniteDimensional

variable {K Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  (η : Measure Y) [IsFiniteMeasureOnCompacts η]

/-- A weighted integral of a family of functions in a finite-dimensional space of
functions stays in that space. -/
theorem integral_mul_mem (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]
    {s : Y → ℂ} (hs : Continuous s) (hsc : HasCompactSupport s) {t : Y → K → ℂ}
    (ht : ∀ k, Continuous fun y => t y k) (htW : ∀ y, t y ∈ W) :
    (fun k => ∫ y, s y * t y k ∂η) ∈ W := by
  let bas := Module.finBasis ℂ W
  let tW : Y → W := fun y => ⟨t y, htW y⟩
  have htc : Continuous tW := (continuous_pi ht).subtype_mk _
  have hcoord (i : Fin (Module.finrank ℂ W)) : Continuous fun y => bas.coord i (tW y) :=
    (bas.coord i).continuous_of_finiteDimensional.comp htc
  have hk (y : Y) (k : K) : t y k = ∑ i, bas.coord i (tW y) * (bas i : K → ℂ) k := by
    have h := congrArg (fun v : W => (v : K → ℂ) k) (bas.sum_repr (tW y))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact h.symm
  have he : (fun k => ∫ y, s y * t y k ∂η) =
      ∑ i, (∫ y, s y * bas.coord i (tW y) ∂η) • (bas i : K → ℂ) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hk, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_mul_const]
      congr 1
      funext y
      ring
    · intro i _
      have hc : Continuous fun y => s y * (bas.coord i (tW y) * (bas i : K → ℂ) k) :=
        hs.mul ((hcoord i).mul continuous_const)
      exact hc.integrable_of_hasCompactSupport hsc.mul_right
  rw [he]
  exact W.sum_mem fun i _ => W.smul_mem _ (bas i).2

/-- The complex conjugate of a space of functions. -/
def conjSubmodule (W : Submodule ℂ (K → ℂ)) : Submodule ℂ (K → ℂ) :=
  W.map (starLinearEquiv ℂ (A := K → ℂ)).toLinearMap

theorem star_mem_conjSubmodule (W : Submodule ℂ (K → ℂ)) {v : K → ℂ} (hv : v ∈ W) :
    (fun k => conj (v k)) ∈ conjSubmodule W :=
  ⟨v, hv, rfl⟩

instance (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W] :
    FiniteDimensional ℂ (conjSubmodule W) :=
  Module.Finite.of_surjective
    (((starLinearEquiv ℂ (A := K → ℂ)).toLinearMap).submoduleMap W)
    (by rintro ⟨_, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩)

end FiniteDimensional

section Adelic

open scoped CategoryTheory.MonObj
open InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "A∞" => InfiniteAdelicGroupPoints F G
local notation "A_f" => FiniteAdelicGroupPoints F G
local notation "H" => normOneSubgroup F G

/-- Right translation by a point of a compact subgroup of the adelic group preserves
every Haar integral on the norm-one group. -/
theorem integral_mul_right_of_compact [LocallyOfFiniteType G.X.hom]
    (m : Measure H) [m.IsHaarMeasure] (K : Subgroup A) (hK : IsCompact (K : Set A))
    (c : H) (hc : (c : A) ∈ K) (Φ : H → ℂ) :
    ∫ y, Φ (y * c) ∂m = ∫ y, Φ y ∂m := by
  let K' : Subgroup H := K.comap (normOneSubgroup F G).subtype
  have hK' : IsCompact (K' : Set H) :=
    (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hmap := Langlands.CompactFactorization.map_mul_right_eq_self_of_mem m K' hK'
    (k := c) hc
  have hmp : MeasurePreserving (MeasurableEquiv.mulRight c) m m :=
    ⟨(MeasurableEquiv.mulRight c).measurable, hmap⟩
  exact hmp.integral_comp' Φ

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
include hsmooth

/-- A compactly supported continuous weighted integral of left translates
`a ↦ Φ (j y * a)` of a smooth function on the infinite adelic group is smooth. -/
theorem integral_mul_mem_infinitePlotSmooth {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    {w : Y → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w) {j : Y → A∞}
    (hj : Continuous j) {Φ : A∞ → ℂ} (hΦ : Φ ∈ InfinitePlotSmoothFunctions F G) :
    (fun a => ∫ y, w y * Φ (j y * a) ∂ν) ∈ InfinitePlotSmoothFunctions F G := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothIsManifold F G hsmooth
  let := smoothLieGroup F G hsmooth
  have key (f : A∞ → ℂ) (hf : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ f) :
      f ∈ InfinitePlotSmoothFunctions F G :=
    (isPlotSmooth_iff_contMDiff F G hsmooth f).2 hf
  apply key
  have hΦ' := (isPlotSmooth_iff_contMDiff F G hsmooth _).1 hΦ
  let S := tsupport w
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hwc
  let νS : Measure S := ν.comap Subtype.val
  have hS : MeasurableSet S := isClosed_closure.measurableSet
  let _ : IsFiniteMeasure νS := ⟨by
    change ν.comap (Subtype.val : S → Y) univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hS).comap_apply, image_univ, Subtype.range_coe]
    exact hwc.measure_lt_top⟩
  let wS : C(S, ℂ) := ⟨fun y => w y, hw.comp continuous_subtype_val⟩
  let jS : C(S, A∞) := ⟨fun y => j y, hj.comp continuous_subtype_val⟩
  let I := 𝓘(ℝ, smoothModel F d)
  have hH : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ (fun p : A∞ × A∞ => Φ (p.2 * p.1)) :=
    hΦ'.comp (contMDiff_snd.mul contMDiff_fst)
  apply (Langlands.Analysis.CompactManifoldVectorIntegral.contMDiff_weightedIntegral
    νS wS jS hH).congr
  intro a
  change (∫ y, w y * Φ (j y * a) ∂ν) = ∫ y : S, w y • Φ (j y * a) ∂νS
  rw [integral_subtype_comap hS (fun y => w y • Φ (j y * a))]
  simp only [smul_eq_mul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
    by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])).symm

/-- Infinite slices of a compactly supported continuous weighted integral of left
translates `x ↦ φ (u y * x)` are smooth, provided the slices of `φ` are smooth and `φ`
is left invariant under an open subgroup of the finite adelic group. The weight is cut
along the finitely many cosets of that subgroup met by the finite parts of `u`. -/
theorem functionInfiniteSlice_integral_mem {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    {w : Y → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w) {u : Y → A}
    (hu : Continuous u) {φ : A → ℂ} (hφc : Continuous φ)
    (hφ : ∀ b, functionInfiniteSlice F G φ b ∈ InfinitePlotSmoothFunctions F G)
    (L : Subgroup A_f) (hL : IsOpen (L : Set A_f))
    (hφL : ∀ l ∈ L, ∀ x, φ (ofFinite F G l * x) = φ x) (b : A_f) :
    functionInfiniteSlice F G (fun x => ∫ y, w y * φ (u y * x) ∂ν) b ∈
      InfinitePlotSmoothFunctions F G := by
  classical
  have : DiscreteTopology (A_f ⧸ L) := QuotientGroup.discreteTopology hL
  let π : Y → A_f ⧸ L := fun y => ((finite F G (u y))⁻¹ : A_f)
  have hπ : Continuous π :=
    continuous_quotient_mk'.comp ((finite F G).continuous.comp hu).inv
  have hfin : (π '' tsupport w).Finite := (hwc.image hπ).finite_of_discrete
  let r : A_f ⧸ L → A_f := fun q => Quotient.out q
  let wq : A_f ⧸ L → Y → ℂ := fun q y => (if π y = q then 1 else 0) * w y
  have hwq (q : A_f ⧸ L) : Continuous (wq q) :=
    ((continuous_of_discreteTopology
      (f := fun p : A_f ⧸ L => if p = q then (1 : ℂ) else 0)).comp hπ).mul hw
  have hwqc (q : A_f ⧸ L) : HasCompactSupport (wq q) := hwc.mul_left
  let Φ : A_f ⧸ L → A∞ → ℂ := fun q => functionInfiniteSlice F G φ ((r q)⁻¹ * b)
  have hj : Continuous fun y => infinite F G (u y) := (infinite F G).continuous.comp hu
  have hpt (a : A∞) (y : Y) : w y * φ (u y * pair F G a b) =
      ∑ q ∈ hfin.toFinset, wq q y * Φ q (infinite F G (u y) * a) := by
    by_cases hy : y ∈ tsupport w
    · rw [Finset.sum_eq_single (π y)]
      · have hq : ((r (π y) : A_f) : A_f ⧸ L) = π y := QuotientGroup.out_eq' (π y)
        have hmem : (r (π y))⁻¹ * (finite F G (u y))⁻¹ ∈ L := QuotientGroup.eq.mp hq
        have hl : finite F G (u y) * r (π y) ∈ L := by
          simpa only [mul_inv_rev, inv_inv] using L.inv_mem hmem
        have hx : u y * pair F G a b = ofFinite F G (finite F G (u y) * r (π y)) *
            pair F G (infinite F G (u y) * a) ((r (π y))⁻¹ * b) := by
          conv_lhs => rw [← pair_projections F G (u y)]
          rw [pair_mul, ofFinite_eq_pair, pair_mul, one_mul, mul_assoc,
            mul_inv_cancel_left]
        simp only [wq, Φ, functionInfiniteSlice, ↓reduceIte, one_mul]
        rw [hx, hφL _ hl]
      · intro q _ hq
        simp only [wq, Ne.symm hq, ↓reduceIte, zero_mul]
      · intro hn
        exact absurd (hfin.mem_toFinset.mpr ⟨y, hy, rfl⟩) hn
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      refine (Finset.sum_eq_zero fun q _ => ?_).symm
      simp only [wq, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul]
  have he : functionInfiniteSlice F G (fun x => ∫ y, w y * φ (u y * x) ∂ν) b =
      ∑ q ∈ hfin.toFinset, fun a => ∫ y, wq q y * Φ q (infinite F G (u y) * a) ∂ν := by
    funext a
    simp only [Finset.sum_apply]
    change (∫ y, w y * φ (u y * pair F G a b) ∂ν) = _
    rw [← integral_finsetSum]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun y => hpt a y)
    · intro q _
      have h1 : Continuous fun y => (infinite F G (u y) * a, (r q)⁻¹ * b) :=
        (hj.mul continuous_const).prodMk continuous_const
      have h2 : Continuous fun y => pair F G (infinite F G (u y) * a) ((r q)⁻¹ * b) := by
        change Continuous ((fun p : A∞ × A_f => pair F G p.1 p.2) ∘
          fun y => (infinite F G (u y) * a, (r q)⁻¹ * b))
        exact (continuous_pair F G).comp h1
      have hc : Continuous fun y => wq q y * Φ q (infinite F G (u y) * a) := by
        change Continuous fun y => wq q y *
          φ (pair F G (infinite F G (u y) * a) ((r q)⁻¹ * b))
        exact (hwq q).mul (hφc.comp h2)
      exact hc.integrable_of_hasCompactSupport (hwqc q).mul_right
  rw [he]
  exact Submodule.sum_mem _ fun q _ =>
    integral_mul_mem_infinitePlotSmooth hsmooth ν (hwq q) (hwqc q) hj (hφ _)

end Adelic

end NormOneSquareProof

section Main

open scoped CategoryTheory.MonObj
open NormOneSquareProof

/-- The ordinary norm-one Hecke tests are closed under translated squares. For an
ambient lift `φ` of `f`, the function `x ↦ ∫_H conj (φ y) φ (g⁻¹ y x) dm(y)` on the full
adelic group lies in the ordinary Hecke space, with the finite level of `φ` and the sum
of the archimedean coefficient space of `φ` and its complex conjugate, and it restricts
to the translated square of `f`. -/
theorem normOneSquare : NormOneSquareStatement := by
  intro F _ _ G _ _ d hd D m _ f hf g
  have hf' : f ∈ LinearMap.range D.restrict := hf
  obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp hf'
  obtain ⟨⟨hφc, hφs, L, hL, hφL⟩, -, -, b, hl, hr, hi, hj⟩ := φ.property
  let := b.finite
  have hφt := D.isTest φ
  let j : C(normOneSubgroup F G, AdelicGroupPoints F G) :=
    ⟨fun y => ((y⁻¹ * g : normOneSubgroup F G) : AdelicGroupPoints F G),
      continuous_subtype_val.comp (continuous_inv.mul continuous_const)⟩
  let φc : C_c(AdelicGroupPoints F G, ℂ) := ⟨⟨φ.val, hφc⟩, hφt.2.1⟩
  let T := Langlands.Analysis.compactlySupportedLeftTranslateAverage m j
    (star (D.restrict φ)) φc
  have hT (x : AdelicGroupPoints F G) :
      T x = ∫ y, conj (φ.val y) * φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x) ∂m := by
    simp [T, j, φc, Langlands.Analysis.compactlySupportedLeftTranslateAverage_apply,
      CompactlySupportedContinuousMap.star_apply]
  let KA : Subgroup (AdelicGroupPoints F G) := D.K.map (ofInfinite F G).toMonoidHom
  have hKA : IsCompact (KA : Set (AdelicGroupPoints F G)) :=
    D.compact.image (ofInfinite F G).continuous
  let KF : Subgroup (AdelicGroupPoints F G) :=
    (D.Kf : Subgroup (FiniteAdelicGroupPoints F G)).map (ofFinite F G).toMonoidHom
  have hKF : IsCompact (KF : Set (AdelicGroupPoints F G)) :=
    D.compact_finite.image (ofFinite F G).continuous
  have hKAH := compactSubgroup_le_normOneSubgroup F G KA hKA
  have hKFH := compactSubgroup_le_normOneSubgroup F G KF hKF
  have hw : Continuous fun y : normOneSubgroup F G => conj (φ.val y) :=
    Complex.continuous_conj.comp (hφc.comp continuous_subtype_val)
  have hwc : HasCompactSupport fun y : normOneSubgroup F G => conj (φ.val y) :=
    (D.restrict φ).hasCompactSupport.comp_left (g := starRingEnd ℂ) (map_zero _)
  have hs (x : AdelicGroupPoints F G) :
      Continuous fun y : normOneSubgroup F G => φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x) :=
    hφc.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hsc (x : AdelicGroupPoints F G) :
      HasCompactSupport fun y : normOneSubgroup F G =>
        φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x) :=
    (hφt.2.1.comp_homeomorph ((Homeomorph.mulLeft (g : AdelicGroupPoints F G)⁻¹).trans
      (Homeomorph.mulRight x))).comp_isClosedEmbedding
      (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal
  let b' : D.ordinary.Bound :=
    ⟨b.coeff ⊔ conjSubmodule b.coeff, inferInstance, b.level, b.le⟩
  have hmem : (⇑T : AdelicGroupPoints F G → ℂ) ∈ D.ordinary.space := by
    refine ⟨⟨T.continuous, ?_, L, hL, ?_⟩, ⟨_, T.hasCompactSupport, ?_⟩, ?_, b', ?_, ?_, ?_, ?_⟩
    · intro c
      have he : (⇑T : AdelicGroupPoints F G → ℂ) = fun x =>
          ∫ y, conj (φ.val y) * φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x) ∂m := funext hT
      rw [he]
      exact functionInfiniteSlice_integral_mem hd m hw hwc
        (u := fun y : normOneSubgroup F G => (g : AdelicGroupPoints F G)⁻¹ * y)
        (continuous_const.mul continuous_subtype_val) hφc hφs
        (b.level : Subgroup (FiniteAdelicGroupPoints F G)) b.level.isOpen hi c
    · intro l hl x
      rw [hT, hT]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change conj (φ.val y) * φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * (x * ofFinite F G l)) =
        conj (φ.val y) * φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x)
      rw [← mul_assoc, hφL l hl]
    · intro x hx
      exact ⟨x, subset_tsupport _ hx, 1, mul_one _⟩
    · intro x z
      have hz : (z : AdelicGroupPoints F G) = 1 := Subgroup.mem_bot.mp z.property
      have hχ : D.ordinary.χ z = 1 := rfl
      rw [hz, mul_one, hχ, inv_one, Units.val_one, mul_one]
    · intro x
      apply Submodule.mem_sup_right
      have hk (k : D.ordinary.K) : T ((ofInfinite F G k.val)⁻¹ * x) =
          ∫ y, φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x) *
            conj (φ.val (y * ofInfinite F G k.val)) ∂m := by
        have hc : ofInfinite F G k.val ∈ KA := Subgroup.mem_map_of_mem _ k.property
        rw [hT, ← integral_mul_right_of_compact m KA hKA ⟨_, hKAH hc⟩ hc
          (fun y => conj (φ.val y) * φ.val ((g : AdelicGroupPoints F G)⁻¹ * y *
            ((ofInfinite F G k.val)⁻¹ * x)))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change conj (φ.val ((y : AdelicGroupPoints F G) * ofInfinite F G k.val)) *
            φ.val ((g : AdelicGroupPoints F G)⁻¹ *
              ((y : AdelicGroupPoints F G) * ofInfinite F G k.val) *
              ((ofInfinite F G k.val)⁻¹ * x)) = _
        have he : (g : AdelicGroupPoints F G)⁻¹ *
            ((y : AdelicGroupPoints F G) * ofInfinite F G k.val) *
            ((ofInfinite F G k.val)⁻¹ * x) = (g : AdelicGroupPoints F G)⁻¹ * y * x := by
          group
        rw [he, mul_comm]
      have he : (fun k : D.ordinary.K => T ((ofInfinite F G k.val)⁻¹ * x)) = fun k =>
          ∫ y, φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x) *
            conj (φ.val (y * ofInfinite F G k.val)) ∂m := funext hk
      rw [he]
      exact integral_mul_mem m (conjSubmodule b.coeff) (hs x) (hsc x)
        (t := fun y k => conj (φ.val (y * ofInfinite F G k.val)))
        (fun k => Complex.continuous_conj.comp
          (hφc.comp (continuous_subtype_val.mul continuous_const)))
        (fun y => star_mem_conjSubmodule _ (hr y))
    · intro x
      apply Submodule.mem_sup_left
      have hk (k : D.ordinary.K) : T (x * D.ordinary.θ (ofInfinite F G k.val)) =
          ∫ y, conj (φ.val y) *
            φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x * ofInfinite F G k.val) ∂m := by
        rw [hT]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change conj (φ.val y) *
          φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * (x * ofInfinite F G k.val)) = _
        rw [← mul_assoc]
      have he : (fun k : D.ordinary.K => T (x * D.ordinary.θ (ofInfinite F G k.val))) =
          fun k => ∫ y, conj (φ.val y) *
            φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x * ofInfinite F G k.val) ∂m :=
        funext hk
      rw [he]
      exact integral_mul_mem m b.coeff hw hwc
        (t := fun y k => φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x * ofInfinite F G k.val))
        (fun k => hφc.comp (((continuous_const.mul continuous_subtype_val).mul
          continuous_const).mul continuous_const))
        (fun y => hr ((g : AdelicGroupPoints F G)⁻¹ * y * x))
    · intro k hk x
      have hc : ofFinite F G k ∈ KF := Subgroup.mem_map_of_mem _ (b.le hk)
      rw [hT, hT, ← integral_mul_right_of_compact m KF hKF ⟨_, hKFH hc⟩ hc
        (fun y => conj (φ.val y) * φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change conj (φ.val y) * φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * (ofFinite F G k * x)) =
        conj (φ.val ((y : AdelicGroupPoints F G) * ofFinite F G k)) *
          φ.val ((g : AdelicGroupPoints F G)⁻¹ * ((y : AdelicGroupPoints F G) * ofFinite F G k) * x)
      have h1 := hj k hk (y : AdelicGroupPoints F G)
      change φ.val ((y : AdelicGroupPoints F G) * ofFinite F G k) = φ.val y at h1
      rw [h1]
      simp only [mul_assoc]
    · intro k hk x
      rw [hT, hT]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change conj (φ.val y) * φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * (x * ofFinite F G k)) = _
      have h1 := hj k hk ((g : AdelicGroupPoints F G)⁻¹ * y * x)
      change φ.val ((g : AdelicGroupPoints F G)⁻¹ * y * x * ofFinite F G k) = _ at h1
      rw [← mul_assoc, h1]
  refine ⟨⟨⇑T, hmem⟩, ?_⟩
  ext x
  simp [hT, translatedSquare_apply]

end Main

end Langlands.Stabilization.Ordinary.Spectral
