import Langlands.Analysis.Meromorphic.CompactChartWeightedIntegration
import Langlands.Covering.GenuineArchimedeanChartProduct
import Langlands.Covering.KazhdanPatterson.KPSimpleRootFixedLevelChartFormula
import Langlands.Covering.KazhdanPatterson.KPSectionOrbitCoordinates
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smoothness of the simple intertwining integral in a convergence chamber -/

noncomputable section

open Filter MeasureTheory NumberField Set Topology
open Langlands.Analysis Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open Langlands.Global.ArchimedeanGL (matrixUnitDomain unitsChart)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K]

local notation "Places" => ArchimedeanPlaceIndex K
local notation "Scalars" => archimedeanPlaceScalar K
local notation "W" => ℝ × ℝ

/-- The product of the rank-one chart rectangles over the archimedean places. -/
def kpRankOneChartDomain (K : Type*) [Field K] : Set (ArchimedeanPlaceIndex K → W) :=
  Set.pi univ (fun _ => kpRankOneChartRectangle)

theorem isCompact_kpRankOneChartDomain : IsCompact (kpRankOneChartDomain K) :=
  isCompact_univ_pi fun _ => isCompact_kpRankOneChartRectangle

variable [NumberField K]

/-- In the domain where its rank-one weights are integrable, the archimedean
product integral preserves real smoothness of a jointly smooth amplitude. -/
theorem contDiffOn_kpRankOneChartIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : IsOpen s) (u : Places → ℂ) (hu : ∀ v, 0 < (u v).re)
    {f : V × (Places → W) → ℂ} (hf : ContDiffOn ℝ ∞ f (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x => kpRankOneChartIntegral u (fun y => f (x, y))) s := by
  let k := kpRankOneChartDomain K
  let : CompactSpace k := isCompact_iff_compactSpace.mp isCompact_kpRankOneChartDomain
  let point (z : ∀ v : Places, Scalars v) : k :=
    ⟨fun v => kpRankOneChartCoordinate v (z v),
      fun v _ => kpRankOneChartCoordinate_mem_rectangle v (z v)⟩
  have hp : Measurable point := (Measurable.of_eval fun v =>
    (measurable_kpRankOneChartCoordinate v).comp (measurable_pi_apply v)).subtype_mk
  have hw (v : Places) : Integrable (kpRankOneChartWeight v (u v)) volume := by
    cases v with
    | inl v => exact integrable_cotangentMellinWeight (hu (.inl v))
    | inr v => exact integrable_polarMellinWeight (hu (.inr v))
  simpa only [kpRankOneChartIntegral, point, smul_eq_mul] using
    contDiffOn_integral_compactChart hs isOpen_univ (subset_univ k) hf point hp
      (Integrable.fintype_prod_dep hw)

variable {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "G∞" => ArchimedeanGL K r
local notation "M" => ArchimedeanMatrix K r
local notation "I∞" => 𝓘(ℝ, M)
local notation "coords" => archimedeanGLCoordinates K r
local notation "pr∞" => AdelicGL.infinite K r
local notation "prf" => AdelicGL.finite K r
local notation "include∞" => AdelicGL.ofInfinite K r
local notation "unit" => OpenPartialHomeomorph.symm (unitsChart K r)

private local instance : TopologicalSpace E := D.adelicTopology

include hOpen hπ in
/-- Smoothness in a lifted matrix chart at each left translate gives smoothness
in the archimedean directions. Conjugation converts the left chart to a right
slice as used by `IsArchimedeanSmooth`. -/
private theorem isArchimedeanSmooth_of_left_unitLift {s : Set M}
    (hs : IsOpen s) (h1 : (1 : M) ∈ s) {lift : M → E}
    (hLift : ContinuousOn lift s) (hLift1 : lift 1 = 1)
    (hProj : ∀ x ∈ s, p (lift x) = include∞ ((coords).symm (unit x)))
    {φ : E → ℂ} (h : ∀ g, ContDiffOn ℝ ∞ (fun x => φ (lift x * g)) s) :
    IsArchimedeanSmooth p φ := by
  let := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  obtain ⟨o, ho, hpo⟩ := hp (1 : E)
  intro g
  let U : Set G∞ := Units.val ⁻¹' s
  have hU : IsOpen U := hs.preimage Units.continuous_val
  have hU1 : (1 : G∞) ∈ U := h1
  let F : G∞ → ℂ := fun z => φ (lift z.val * g)
  have hF : ContMDiffOn I∞ 𝓘(ℝ, ℂ) ∞ F U :=
    (h g).contMDiffOn.comp Units.contMDiff_val.contMDiffOn (fun _ hz => hz)
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I∞) (1 : G∞)).mem_iff.mp
      (hU.mem_nhds hU1)
  let H : G∞ → ℂ := fun z => χ z • F z
  have hH : ContMDiff I∞ 𝓘(ℝ, ℂ) ∞ H := by
    apply contMDiff_of_tsupport
    intro z hz
    have hzU : z ∈ U := hχU (tsupport_smul_subset_left _ _ hz)
    exact χ.contMDiffAt.smul ((hF z hzU).contMDiffAt (hU.mem_nhds hzU))
  let gArch := coords (pr∞ (p g))
  refine ⟨⟨fun x => H (gArch * coords x * gArch⁻¹), ?_⟩, ?_⟩
  · have hc : ContMDiff I∞ I∞ ∞ (fun z : G∞ => gArch * z * gArch⁻¹) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    change ContMDiff I∞ 𝓘(ℝ, ℂ) ∞
      (fun z : G∞ => H (gArch * coords ((coords).symm z) * gArch⁻¹))
    simpa only [ContinuousMulEquiv.apply_symm_apply, Function.comp_def] using hH.comp hc
  let q : E → E := fun y => g * y * g⁻¹
  let z : E → G∞ := fun y => coords (pr∞ (p (q y)))
  have hq : Tendsto q (𝓝 1) (𝓝 1) :=
    ((continuous_const.mul continuous_id).mul continuous_const).tendsto' 1 1 (by simp)
  have hz : Tendsto z (𝓝 1) (𝓝 1) :=
    ((coords).continuous.comp (pr∞.continuous.comp hp.continuous)).tendsto' 1 1
      (by simp) |>.comp hq
  have hL : Tendsto (fun y => lift (z y).val) (𝓝 1) (𝓝 1) := by
    have hAt : Tendsto lift (𝓝 (1 : M)) (𝓝 (lift 1)) :=
      ((hLift 1 h1).continuousAt (hs.mem_nhds h1)).tendsto
    rw [hLift1] at hAt
    exact hAt.comp ((Units.continuous_val.tendsto' 1 1 rfl).comp hz)
  have hoN : o.source ∈ 𝓝 (1 : E) := o.open_source.mem_nhds ho
  filter_upwards [hq.eventually hoN, hL.eventually hoN, hz.eventually (hU.mem_nhds hU1),
    hz.eventually χ.eventuallyEq_one] with y hqy hly hzy hχy
  intro x hx
  have hz_eq : z y = gArch * coords x * gArch⁻¹ := by
    simp [z, q, gArch, hx]
  have hpq : p (q y) = include∞ ((coords).symm (z y)) := by
    apply (AdelicGL.split K r).injective
    change (pr∞ (p (q y)), prf (p (q y))) =
      (pr∞ (include∞ ((coords).symm (z y))), prf (include∞ ((coords).symm (z y))))
    simp [z, q, hx]
  have hunit : unit (z y).val = z y :=
    (unitsChart K r).left_inv (show z y ∈ (unitsChart K r).source from mem_univ _)
  have hpl := hProj (z y).val hzy
  rw [hunit] at hpl
  have heq : lift (z y).val = q y := o.injOn hly hqy
    ((congrFun hpo _).symm.trans (hpl.trans (hpq.symm.trans (congrFun hpo _))))
  rw [← hz_eq]
  simp [H, F, show χ (z y) = 1 from hχy, heq, q, mul_assoc]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : MeasurableSpace (InfiniteAdeles K) := borel _
private local instance : MeasurableSpace (FiniteAdeles K) := borel _
private local instance : BorelSpace (InfiniteAdeles K) := ⟨rfl⟩
private local instance : BorelSpace (FiniteAdeles K) := ⟨rfl⟩

variable (hA : ∀ a : A, a ^ n = 1) {i i' : Fin r} (hi : i.val + 1 = i'.val)

local notation "sα" => simpleReflection i i'
local notation "Roots" => permutationInversions r sα⁻¹
local notation "S∞" => kpArchimedeanPlaces K
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ

include hi in
/-- The compact profile formula gives archimedean smoothness of the normalized
simple intertwiner wherever the adjacent convergence gap and the rank-one
integrability inequalities hold. -/
theorem isArchimedeanSmooth_kpNormalizedSimpleIntertwining_of_chart
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (a : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K sα))⁻¹)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (μFin : Measure (FiniteAdeles K)) [SigmaFinite μFin] [NeZero μFin]
    {c : ℝ≥0} (hc : 0 < c)
    (hSplit : μ.map (adeleCoordinateSplit K) = c • (infiniteAdeleLebesgue K).prod μFin)
    {m : ℕ} {f : E → ℂ} (hf : Continuous f) (hfs : IsArchimedeanSmooth p f)
    {l : Fin r → ℝ} (hbound : HasKPEisensteinSphericalBound D l f)
    (t : Fin m → E) (ht : ∀ j, pr∞ (p (t j)) = 1)
    (d : Fin m → kpPureArchimedeanSubgroup D) (test : Fin m → E → ℂ)
    (htest : ∀ j, Continuous (test j) ∧ HasKPEisensteinSphericalBound D l (test j))
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hExp : ∀ b : E, pr∞ (p b) = 1 → ∀ q : kpPureArchimedeanSubgroup D,
      f (q.val * b) = ∑ j, kpFixedLevelFiniteSliceCoefficients D d test C b j * f (q.val * t j))
    (ν : Fin r → ℂ) (hν : 1 < (l i + (ν i).re) - (l i' + (ν i').re))
    (B : Places → C(W, E)) (u : Places → ℂ) (hu : ∀ v, 0 < (u v).re)
    (hBf : ∀ v y, prf (p (B v y)) = 1)
    (hBs : ∀ v, ContMDiff 𝓘(ℝ, W) I∞ ∞ (fun y => coords (pr∞ (p (B v y)))))
    (hkernel : ∀ (z : ∀ v : Places, Scalars v) (b : D.RestrictedLocalCovers) (g : E),
      flatBorelFamily p f ν
        ((kpArchimedeanIntertwiningArgument D hA sα a b
          (fun _ => (infiniteAdelePlaceCoordinates K).symm z)).val * g) =
        (∏ v, kpRankOneChartWeight v (u v) (z v)) *
          flatBorelFamily p f ν (kpArchimedeanChartProduct D (fun v => B v)
            (fun v => kpRankOneChartCoordinate v (z v)) * (D.coverMap (D.restrictIn S∞ b) * g))) :
    IsArchimedeanSmooth p
      (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ sα (flatBorelFamily p f ν) ν) := by
  let := D.adelic_isTopologicalGroup hOpen
  let F := flatBorelFamily p f ν
  change IsArchimedeanSmooth p
    (flatBorelFamily p (borelIntertwiningIntegral (U σ hA hσ) μ sα F) _)
  suffices hIntegral : IsArchimedeanSmooth p
      (borelIntertwiningIntegral (U σ hA hσ) μ sα F) from hIntegral.flatBorelFamily _
  obtain ⟨s, lift, hs, h1, hsu, hLift, hLift1, hProj⟩ := exists_kpArchimedeanUnitLift D hOpen hπ
  apply isArchimedeanSmooth_of_left_unitLift D hOpen hπ hs h1 hLift hLift1 hProj
  intro g
  obtain ⟨b, rfl⟩ := D.coverMap_surjective g
  let P := kpArchimedeanChartProduct D (fun v => B v)
  have hP : Continuous P := continuous_kpArchimedeanChartProduct D _ (fun v => (B v).continuous)
  have hPs : ContMDiff 𝓘(ℝ, Places → W) I∞ ∞ (fun y => coords (pr∞ (p (P y)))) :=
    contMDiff_kpArchimedeanChartProduct D _ hBs
  have hPp (y : Places → W) : p (P y) = include∞ ((coords).symm (coords (pr∞ (p (P y))))) := by
    rw [ContinuousMulEquiv.symm_apply_apply]
    have hfin := finite_projection_kpArchimedeanChartProduct D _ hBf y
    change p (P y) = AdelicGL.pair K r (pr∞ (p (P y))) 1
    rw [← hfin, AdelicGL.pair_projections]
  have hUnit : ContMDiffOn I∞ I∞ ∞ (unit : M → G∞) s :=
    (contMDiffOn_isOpenEmbedding_symm (I := I∞) Units.isOpenEmbedding_val).mono hsu
  have hsum (j : Fin m) : ContDiffOn ℝ ∞
      (fun x => kpRankOneChartIntegral u
        (fun y => F (P y * ((lift x * D.coverMap (D.restrictIn S∞ b)) * t j)))) s := by
    refine contDiffOn_kpRankOneChartIntegral hs u hu
      (f := fun z => F (P z.2 * ((lift z.1 * D.coverMap (D.restrictIn S∞ b)) * t j))) ?_
    have hJoint := (hfs.flatBorelFamily ν).contDiffOn_comp_archimedeanLift_mul
      isOpen_univ hs hPs.contMDiffOn hUnit hP.continuousOn hLift
      (fun y _ => hPp y) hProj 1 (D.coverMap (D.restrictIn S∞ b) * t j)
    have hSwap : ContDiff ℝ ∞ (fun z : M × (Places → W) => (z.2, z.1)) :=
      contDiff_snd.prodMk contDiff_fst
    simpa only [Function.comp_def, one_mul, mul_assoc, F] using
      hJoint.comp hSwap.contDiffOn (fun _ hz => ⟨mem_univ _, hz.1⟩)
  let coeff (j : Fin m) :=
    kpSimpleRootFixedLevelChartCoefficient D hA μFin i i' a b d test C j (t j) ν
  have hSmooth : ContDiffOn ℝ ∞
      (fun x => (c ^ Fintype.card Roots : ℝ≥0) • ∑ j, coeff j *
        kpRankOneChartIntegral u
          (fun y => F (P y * ((lift x * D.coverMap (D.restrictIn S∞ b)) * t j)))) s := by
    change ContDiffOn ℝ ∞ (fun x => (↑(c ^ Fintype.card Roots : ℝ≥0) : ℝ) •
      ∑ j, coeff j * kpRankOneChartIntegral u
        (fun y => F (P y * ((lift x * D.coverMap (D.restrictIn S∞ b)) * t j)))) s
    exact (ContDiffOn.sum fun j _ => contDiffOn_const.mul (hsum j)).const_smul _
  apply hSmooth.congr
  intro x hx
  have hfin : prf (p (lift x)) = 1 := by
    rw [hProj x hx]
    exact AdelicGL.finite_pair K r _ 1
  exact kpBorelIntertwiningIntegral_eq_sum_compact_fixedLevelProfiles D hOpen hπ hA hi μFin μ
    σ hσ a b ha hμ hc hSplit hf hbound t ht d test htest C hExp ν hν (fun v => B v) u hkernel
    ⟨lift x, hfin⟩

end Langlands.KazhdanPatterson
