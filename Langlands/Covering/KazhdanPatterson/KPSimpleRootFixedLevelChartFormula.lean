import Langlands.Covering.KazhdanPatterson.KPArchimedeanChartIntegration
import Langlands.Covering.KazhdanPatterson.KPSimpleRootMajorant

/-! # Compact profiles of a fixed-level simple intertwining integral -/

noncomputable section

open Filter MeasureTheory NumberField Set
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open scoped BigOperators Classical NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "S" => kpArchimedeanPlaces K

/-- Every purely archimedean element admits a family of local representatives
that is the identity at every finite place. -/
theorem exists_kpArchimedeanCoverRepresentative (d : kpPureArchimedeanSubgroup D) :
    ∃ x : D.RestrictedLocalCovers, D.restrictIn S x = x ∧ D.coverMap x = d.val := by
  let v₀ : KTheory.NumberFieldPlace K := Sum.inr (Classical.choice inferInstance)
  let x : D.RestrictedLocalCovers :=
    ⟨fun v => ⟨if v = v₀ then d.val.left else 1, d.val.right v⟩, by
      filter_upwards [d.val.right.eventually, eventually_cofinite_ne v₀] with v hv hne
      exact (D.mem_liftedLevel_iff v _).mpr ⟨ite_eq_right hne, hv⟩⟩
  have hx : D.coverMap x = d.val := by
    apply NormalizedTwoCocycle.Extension.ext
    · change (∏ᶠ v, if v = v₀ then d.val.left else 1) = d.val.left
      rw [finprod_eq_single _ v₀ fun v hv => ite_eq_right hv, ite_eq_left rfl]
    · apply RestrictedProduct.ext
      intro v
      rfl
  refine ⟨x, ?_, hx⟩
  apply RestrictedProduct.ext
  rintro (v | w)
  · have hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∉ S := by simp [kpArchimedeanPlaces]
    rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem x hv]
    apply NormalizedTwoCocycle.Extension.ext
    · simp [x, v₀]
    · rw [← kpAdelicGLEval_projection_coverMap, hx]
      change 1 = kpAdelicGLEval r (Sum.inl v) (p d.val)
      rw [← (kpAdelicGLEval r (Sum.inl v)).map_one]
      apply Units.ext
      ext i j
      simp only [kpAdelicGLEval_apply_val]
      have hd : AdelicGL.finite K r (p d.val) = 1 := d.property
      have hij := congrArg (fun g : FiniteAdelicGL K r =>
        (finitePlaceCompletionRingEquiv v).symm (g i j v)) hd
      rw [← (AdelicGL.finite K r).map_one] at hij
      exact hij.symm
  · exact RestrictedProductCocycleData.restrictIn_apply_of_mem x ⟨w, rfl⟩

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) {k k' : Fin r} (hk : k.val + 1 = k'.val)

local notation "s" => simpleReflection k k'
local notation "Roots" => permutationInversions r s⁻¹
local notation "Places" => ArchimedeanPlaceIndex K
local notation "Scalars" => archimedeanPlaceScalar K
local notation "W" => ℝ × ℝ
local notation "H" => fun (ν : Fin r → ℂ) (e : E) => borelIwasawaHeightCharacter ν (p e)
local notation "B∞" => kpArchimedeanIntertwiningArgument D hA s

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : MeasurableSpace (InfiniteAdeles K) := borel _
private local instance : BorelSpace (InfiniteAdeles K) := ⟨rfl⟩
private local instance : MeasurableSpace (FiniteAdeles K) := borel _
private local instance : SecondCountableTopology (InfiniteAdeles K) :=
  infiniteAdeles_secondCountableTopology K

variable (μFin : Measure (FiniteAdeles K))

/-- The finite coefficient of a compact profile, normalized by the height of
the purely finite representative used in that profile. -/
def kpSimpleRootFixedLevelChartCoefficient
    (i i' : Fin r) (a b : D.RestrictedLocalCovers) {m : ℕ}
    (d : Fin m → kpPureArchimedeanSubgroup D) (test : Fin m → E → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) (t : E) (ν : Fin r → ℂ) : ℂ :=
  kpFixedLevelFiniteCoefficientIntegral D hA (simpleReflection i i') μFin a b d test C j ν / H ν t

variable (μ : Measure (Adeles K)) [SigmaFinite μFin] [NeZero μFin]

include hOpen hπ hk in
/-- The coefficients in the compact profile expansion of a simple intertwiner
are fixed along purely archimedean left translates of its right argument. -/
theorem kpBorelIntertwiningIntegral_eq_sum_compact_fixedLevelProfiles
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (a b : D.RestrictedLocalCovers) (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K s))⁻¹)
    (hμ : IsCovolumeOneAdeleHaar μ) {c : ℝ≥0} (hc : 0 < c)
    (hSplit : μ.map (adeleCoordinateSplit K) = c • (infiniteAdeleLebesgue K).prod μFin)
    {m : ℕ} {f : E → ℂ} (hf : Continuous f) {l : Fin r → ℝ}
    (hbound : HasKPEisensteinSphericalBound D l f)
    (t : Fin m → E) (ht : ∀ j, AdelicGL.infinite K r (p (t j)) = 1)
    (d : Fin m → kpPureArchimedeanSubgroup D) (test : Fin m → E → ℂ)
    (htest : ∀ i, Continuous (test i) ∧ HasKPEisensteinSphericalBound D l (test i))
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hExp : ∀ e : E, AdelicGL.infinite K r (p e) = 1 → ∀ u : kpPureArchimedeanSubgroup D,
      f (u.val * e) = ∑ j, kpFixedLevelFiniteSliceCoefficients D d test C e j * f (u.val * t j))
    (ν : Fin r → ℂ) (hν : 1 < (l k + (ν k).re) - (l k' + (ν k').re))
    (B : Places → W → E) (u : Places → ℂ)
    (hkernel : ∀ (z : ∀ v : Places, Scalars v) (b' : D.RestrictedLocalCovers) (g : E),
      flatBorelFamily p f ν ((B∞ a b'
        (fun _ => (infiniteAdelePlaceCoordinates K).symm z)).val * g) =
        (∏ v, kpRankOneChartWeight v (u v) (z v)) *
          flatBorelFamily p f ν (kpArchimedeanChartProduct D B
            (fun v => kpRankOneChartCoordinate v (z v)) * (D.coverMap (D.restrictIn S b') * g)))
    (q : kpPureArchimedeanSubgroup D) :
    borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ s
      (flatBorelFamily p f ν) (q.val * D.coverMap b) =
      (c ^ Fintype.card Roots : ℝ≥0) • ∑ j,
        kpSimpleRootFixedLevelChartCoefficient D hA μFin k k' a b d test C j (t j) ν *
          kpRankOneChartIntegral u (fun y => flatBorelFamily p f ν
            (kpArchimedeanChartProduct D B y * ((q.val * D.coverMap (D.restrictIn S b)) * t j))) := by
  obtain ⟨x, hx, hq⟩ := exists_kpArchimedeanCoverRepresentative D q
  have hx' : D.restrictIn Sᶜ x = 1 := by
    conv_lhs => rw [← hx]
    simpa only [compl_compl] using D.restrictIn_restrictIn_compl Sᶜ x
  let b' := x * b
  have hb' : D.coverMap b' = q.val * D.coverMap b := by
    rw [show b' = x * b by rfl, map_mul, hq]
  have hbArch : D.coverMap (D.restrictIn S b') = q.val * D.coverMap (D.restrictIn S b) := by
    rw [show b' = x * b by rfl, map_mul, hx, map_mul, hq]
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hl := integrable_iwasawaWeight_simpleReflection_comp U hk
    (fun i => l i + (ν i).re) hν μ hμ (D.coverMap b')
  obtain ⟨hArch, hFin⟩ := integrable_kpIntertwiningSeparatedWeights_of_integrable D hOpen hπ hA s
    μ (infiniteAdeleLebesgue K) μFin σ hσ a b' ha hc hSplit _ hl
  rw [← hb', kpBorelIntertwiningIntegral_eq_sum_fixedLevelProfiles D hOpen hπ hA s μ
    (infiniteAdeleLebesgue K) μFin σ hσ a b' ha hSplit hf hbound t d test htest C hExp ν hArch hFin]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hcoef : kpFixedLevelFiniteCoefficientIntegral D hA s μFin a b' d test C j ν =
      kpFixedLevelFiniteCoefficientIntegral D hA s μFin a b d test C j ν := by
    simp only [kpFixedLevelFiniteCoefficientIntegral, kpFiniteIntertwiningArgument, b', map_mul,
      hx', one_mul]
  have hP := kpArchimedeanProfileIntegral_simpleRoot_eq D hk hA B a b' f (t j) ν u
    (fun z => hkernel z b' (t j)) (ht j)
  rw [hbArch] at hP
  rw [kpSimpleRootFixedLevelChartCoefficient, hcoef, ← hP]
  have hH : H ν (t j) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hH]

end Langlands.KazhdanPatterson
