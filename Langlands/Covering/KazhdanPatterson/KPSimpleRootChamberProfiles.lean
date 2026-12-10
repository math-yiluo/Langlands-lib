import Langlands.Covering.KazhdanPatterson.KPSimpleRootChamberSmoothness
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel
import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Global.Factors.CuspidalPairEisensteinUnfoldingCells

/-! # Simple-root profiles on a fixed space of sections -/

noncomputable section

open Filter MeasureTheory NumberField Set Topology
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K]
  {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "E∞" => kpPureArchimedeanSubgroup D
local notation "Places" => ArchimedeanPlaceIndex K
local notation "W" => ℝ × ℝ
local notation "S∞" => kpArchimedeanPlaces K
local notation "Ω" => kpPowerCenterPreimage D c →* ℂˣ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "I" => borelIntertwiningIntegral U
local notation "N" => kpNormalizedIntertwining D hOpen hπ hA σ hσ
local notation "coords" => archimedeanGLCoordinates K r
local notation "pr∞" => AdelicGL.infinite K r
local notation "prf" => AdelicGL.finite K r

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : MeasurableSpace (InfiniteAdeles K) := borel _
private local instance : MeasurableSpace (FiniteAdeles K) := borel _
private local instance : BorelSpace (InfiniteAdeles K) := ⟨rfl⟩
private local instance : BorelSpace (FiniteAdeles K) := ⟨rfl⟩

/-- In the compact picture the normalized integral commutes with right
translation by every element over the standard compact subgroup. -/
theorem kpNormalizedIntertwining_comp_right_of_mem_standardCompact
    (μ : Measure (Adeles K)) (w : Equiv.Perm (Fin r))
    (ν : Fin r → ℂ) (f : E → ℂ) (g : E) {k : E} (hk : p k ∈ standardCompact K r) :
    N μ w (flatBorelFamily p (fun x => f (x * k)) ν) ν g =
      N μ w (flatBorelFamily p f ν) ν (g * k) := by
  have hEq (f' : E → ℂ) (e : E) :
      borelFlatIntertwiningInCompactPicture U μ w ν f' e =
        N μ w (flatBorelFamily p f' ν) ν e := by
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p e)
    rw [borelFlatIntertwiningInCompactPicture_eq U μ w ν f' ht,
      borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w _ ν ht]
    change (borelHeightCharacter (ν ∘ w.symm) t)⁻¹ *
      (borelHeightCharacter (ν ∘ w.symm) t * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ (borelHeightCharacter_ne_zero _ _), one_mul]
  rw [← hEq, ← hEq]
  exact borelFlatIntertwiningInCompactPicture_comp_right_of_mem_standardCompact U μ w ν f g hk

variable {i i' : Fin r} (hi : i.val + 1 = i'.val)

local notation "sα" => simpleReflection i i'
local notation "e" => kpSimpleRootEmbedding hi

/-- The chart maps and finite coefficient data of a fixed-level simple-root
expansion. The chart maps take values over the purely archimedean subgroup. -/
structure KPSimpleRootChartProfiles where
  convergenceGap : ℝ
  count : ℕ
  shift : Places → ℂ
  chart : Places → C(W, E)
  anchor : E → Fin count → E
  coefficient : (Fin r → ℂ) → E → Fin count → ℂ
  finiteProjection : ∀ v y, prf (p (chart v y)) = 1
  smoothProjection : ∀ v, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
    (fun y => coords (pr∞ (p (chart v y))))

include hi in
/-- On a fixed finite level and for a fixed inducing character, a simple
intertwiner has a compact chart expansion uniform in the input section. The
same convergence gap suffices for the normalized integral to belong to the
conjugate section space and preserve the level. -/
theorem exists_kpSimpleRootChamberProfiles [Finite A]
    {ε : A →* ℂˣ} {ω₀ : Ω} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω₀) (hl : IsKPEisensteinExponent D c ω₀ l)
    (η : Ideles K →* kpPowerCenterPreimage D c)
    (hη : ∀ a, η a = kpAdelicPowerCoroot D c
      ((e).injective.ne (one_ne_zero : (1 : Fin 2) ≠ 0)) a)
    (J : Subgroup E) (hJ : ∀ᶠ k in 𝓝 (1 : E), pr∞ (p k) = 1 → k ∈ J)
    (hJstd : ∀ k : J, p k.val ∈ standardCompact K r)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (μFin : Measure (FiniteAdeles K)) [SigmaFinite μFin] [NeZero μFin]
    {bScale : ℝ≥0} (hc : 0 < bScale)
    (hSplit : μ.map (adeleCoordinateSplit K) = bScale • (infiniteAdeleLebesgue K).prod μFin) :
    ∃ P : KPSimpleRootChartProfiles D,
      (∀ ν : Fin r → ℂ, P.convergenceGap < (ν i).re - (ν i').re →
        ∀ v, 0 < (kpRankOneChartParameter e v (P.shift v) ν).re) ∧
      ∀ f ∈ S ω₀, (∀ (k : J) g, f (g * k.val) = f g) →
        ∀ ν : Fin r → ℂ, P.convergenceGap < (ν i).re - (ν i').re →
          N μ sα (flatBorelFamily p f ν) ν ∈ S (kpEisensteinWeylCharacter D c σ hσ sα ω₀) ∧
          (∀ (k : J) g, N μ sα (flatBorelFamily p f ν) ν (g * k.val) =
            N μ sα (flatBorelFamily p f ν) ν g) ∧
          ∀ (g : E) (q : E∞),
            I μ sα (flatBorelFamily p f ν) (q.val * g) =
              ∑ j, P.coefficient ν g j * kpRankOneChartIntegral
                (fun v => kpRankOneChartParameter e v (P.shift v) ν) (fun y =>
                  flatBorelFamily p f ν
                    (kpArchimedeanChartProduct D (fun v => P.chart v) y * q.val * P.anchor g j)) := by
  let := D.adelic_isTopologicalGroup hOpen
  have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
  obtain ⟨m, t, d, test, C, ht, htest, hExp⟩ :=
    exists_kpFixedLevelFiniteSliceExpansion D hOpen hπ c σ hσ hr hA ω₀ J hJ
  let repr (g : E) : D.RestrictedLocalCovers := (D.coverMap_surjective g).choose
  have hRepr (g : E) : D.coverMap (repr g) = g := (D.coverMap_surjective g).choose_spec
  let a₀ := repr ((σ (GroupScheme.GeneralLinear.permGL K sα))⁻¹)
  have ha₀ : D.coverMap a₀ = (σ (GroupScheme.GeneralLinear.permGL K sα))⁻¹ := hRepr _
  have hpa₀ : p (D.coverMap a₀) = permutation r (Adeles K) sα⁻¹ := by
    rw [ha₀, map_inv, ← kpEisensteinWeylLift_apply D σ sα]
    change (p (σ (permutation r K sα)))⁻¹ = _
    rw [hσ, CuspidalPairEisenstein.rational_permutation, map_inv]
  obtain ⟨β, B, hBf, hBs, _, hKer⟩ :=
    exists_kpSimpleRootArchimedeanCharts D c hi hA hOpen hπ σ hσ U ω₀ hω.1 η hη a₀ hpa₀
  have he₀ : e 0 = i := Fin.ext (Nat.add_zero _)
  have he₁ : e 1 = i' := Fin.ext hi
  obtain ⟨R, hR⟩ := (Set.finite_range
    (fun v : Places => -(kpRankOneChartParameter e v (β v) 0).re)).bddAbove
  let a (g : E) (j : Fin m) := D.coverMap (D.restrictIn S∞ (repr g)) * t j
  let c₀ : ℂ := ((↑(bScale ^ Fintype.card (permutationInversions r sα⁻¹) : ℝ≥0) : ℝ) : ℂ)
  let coeff (ν : Fin r → ℂ) (g : E) (j : Fin m) :=
    c₀ * kpSimpleRootFixedLevelChartCoefficient D hA μFin i i' a₀ (repr g) d test C j (t j) ν
  have hU (ν : Fin r → ℂ) (hν : max R (1 - l i + l i') < (ν i).re - (ν i').re)
      (v : Places) : 0 < (kpRankOneChartParameter e v (β v) ν).re := by
    rw [kpRankOneChartParameter_re, he₀, he₁]
    have hv := hR (mem_range_self v)
    linarith [lt_of_le_of_lt (le_max_left R (1 - l i + l i')) hν]
  refine ⟨⟨max R (1 - l i + l i'), m, β, B, a, coeff, hBf, hBs⟩, hU, ?_⟩
  intro f hf hfix ν hν
  have hGap : 1 < (l i + (ν i).re) - (l i' + (ν i').re) := by
    linarith [lt_of_le_of_lt (le_max_right R (1 - l i + l i')) hν]
  have hbound {f' : E → ℂ} (hf' : f' ∈ S ω₀) : HasKPEisensteinSphericalBound D l f' :=
    kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl hf'
  have hTest (j : Fin m) : Continuous (test j) ∧ HasKPEisensteinSphericalBound D l (test j) :=
    ⟨(htest j).1.1.1, hbound (htest j).1⟩
  have hK := hKer hf.1.1 hf.1.2.2.2 ν
  have hSmooth := isArchimedeanSmooth_kpNormalizedSimpleIntertwining_of_chart D hOpen hπ hA hi
    σ hσ a₀ ha₀ μ hμ μFin hc hSplit hf.1.1 hf.1.2.1 (hbound hf) t ht d test
    hTest C (hExp f hf hfix) ν hGap B _ (hU ν hν) hBf hBs hK
  have hConj := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ sα ω₀ _).mpr rfl
  refine ⟨kpNormalizedIntertwining_mem_kpEisensteinSections_of_isArchimedeanSmooth
    D c hOpen hπ hA σ hσ μ hμ sα hConj hf (isFlatBorelFamily_flatBorelFamily p f) ν hSmooth,
    ?_, ?_⟩
  · intro k g
    rw [← kpNormalizedIntertwining_comp_right_of_mem_standardCompact D hOpen hπ hA σ hσ μ
      sα ν f g (hJstd k), funext (hfix k)]
  · intro g q
    have h := kpBorelIntertwiningIntegral_eq_sum_compact_fixedLevelProfiles D hOpen hπ hA hi
      μFin μ σ hσ a₀ (repr g) ha₀ hμ hc hSplit hf.1.1 (hbound hf) t ht d test hTest C
      (hExp f hf hfix) ν hGap (fun v => B v) _ hK q
    rw [hRepr] at h
    simpa only [coeff, a, mul_assoc, ← Finset.mul_sum, c₀, NNReal.smul_def,
      Complex.real_smul] using h

end Langlands.KazhdanPatterson
