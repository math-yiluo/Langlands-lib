import Langlands.Covering.KazhdanPatterson.KPEllipticClassSummation
import Langlands.Covering.KazhdanPatterson.KPRankTwoBadLiftTranslation
import Langlands.Covering.KazhdanPatterson.KPRankTwoPowerOrbitExtension
import Langlands.Covering.KazhdanPatterson.KPRankTwoClassExhaustion
import Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures
import Langlands.TraceFormula.AdelicRegularCentralizerCompact
import Langlands.TraceFormula.TwistedSupportCompact

/-! # Stabilization of elliptic class periods on compact windows -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open _root_.MeasureTheory
open scoped CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson
open RankTwoMoments Filter
open GeneralLinear (scalar)
open scoped _root_.Topology
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero r
local notation "p" => kpSplitCentreQuotientProjection D hr
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "Y" => LeftQuotient Δ
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (N) := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K (r+1)
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
local notation "R" => kpTraceNormOneEmbedding K (r+1)
local notation "X₀" => RationalGL K (r+1)
local notation "Z" => twistedCentralizer (MonoidHom.id _)
open NormalizedTwoCocycle.Extension (inl projection)
local notation "ν₀" => ordinaryPeriodMeasure K r
local notation "O" => rationalClassPeriod Δ R ν₀

/-- Translate an ordinary norm-one test by a rational scalar. -/
def kpRationalScalarTest (a : Kˣ) (F : C_c(↥N, ℂ)) : C_c(↥N, ℂ) :=
  ⟨⟨fun g => F (R (scalar a) * g), F.continuous.comp (continuous_const.mul continuous_id)⟩,
    F.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft _)⟩

private theorem kernel_translate {A G : Type} [Group A] [Group G]
    (Γ : Subgroup G) (σ : A →* G) (a x : A)
    (ha : ∀ y, ConjClasses.mk y = ConjClasses.mk x ↔
      ConjClasses.mk (a * y) = ConjClasses.mk (a * x))
    (h : ∀ g : G, Commute (σ a) g) (F : G → ℂ) (z : LeftQuotient Γ) :
    rationalClassKernel Γ σ F (ConjClasses.mk (a * x)) z =
      rationalClassKernel Γ σ (fun g => F (σ a * g)) (ConjClasses.mk x) z := by
  let e : {y : A // ConjClasses.mk y = ConjClasses.mk x} ≃
      {y : A // ConjClasses.mk y = ConjClasses.mk (a * x)} :=
    Equiv.subtypeEquiv (Equiv.mulLeft a) ha
  unfold rationalClassKernel
  rw [← e.tsum_eq]
  apply tsum_congr
  intro y
  change F (z.out⁻¹ * σ (a * y.val) * z.out) = F (σ a * (z.out⁻¹ * σ y.val * z.out))
  rw [map_mul, ← mul_assoc, (h z.out⁻¹).symm.eq]
  simp only [mul_assoc]

/-- Moving a scalar from the rational class to the test leaves the window unchanged. -/
theorem kpRationalScalarTest.period (a : Kˣ) (F : C_c(↥N, ℂ)) (B : Set Y) (x : X₀) :
    O F B (ConjClasses.mk (scalar a * x)) = O (kpRationalScalarTest a F) B (ConjClasses.mk x) := by
  unfold rationalClassPeriod
  apply integral_congr_ae
  filter_upwards with z
  refine kernel_translate Δ R (scalar a) x ?_ ?_ F z
  · intro y
    rw [← kpTraceClassTranslate_mk, ← kpTraceClassTranslate_mk,
      (kpTraceClassTranslate_injective (r := r+1) a).eq_iff]
  · intro g
    apply Subtype.ext
    change AdelicGL.rational K (r+1) (scalar a) * g.val = g.val * AdelicGL.rational K (r+1) (scalar a)
    rw [AdelicGL.rational, Matrix.GeneralLinearGroup.map_scalar]
    exact Matrix.GeneralLinearGroup.scalar_commute _ _

variable [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
    {ι : Type*} {l : Filter ι}
    {B : ι → Set (LeftQuotient (adelicDeterminantNormOneRational K (r+1)))}
    (hex : ∀ A : Set (↥(AdelicGL.determinantNormOne K (r+1))), IsCompact A →
      ∀ᶠ i in l, ∀ g ∈ A, leftQuotientMap (adelicDeterminantNormOneRational K (r+1)) g ∈ B i)
include hex

/-- All the conjugators needed for one regular elliptic orbit are eventually
inside the windows modulo the rational subgroup. -/
theorem kpElliptic_conjugators (x : X₀) (hx : IsRegularElliptic x) {A : Set (↥N)} (hA : IsCompact A) :
    ∀ᶠ i in l, ∀ g : N, g⁻¹ * R x * g ∈ A → leftQuotientMap Δ g ∈ B i := by
  have hcpt := adelicRegularCentralizerCompactQuotient K (r+1) x hx.2 hx.1
  have hclosed := isClosed_normOneRationalConjugacyOrbit K (r+1) hr x hx.1 (R x) rfl
  obtain ⟨S,hS,h⟩ := exists_isCompact_twistedConj_mem Δ (ContinuousMulEquiv.refl N)
    (R x) hcpt hclosed hA
  filter_upwards [hex S hS] with i hi g hg
  obtain ⟨a,ha,y,hy,rfl⟩ := h g hg
  rw [show leftQuotientMap Δ (a * y) = leftQuotientMap Δ y from
    LeftCosetSpace.mk_subgroup_mul Δ ⟨a,ha⟩ y]
  exact hi y hy

variable [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    {m : Measure (AdelicGL.determinantNormOne K (r+1))} [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (hν : IsCompatible (adelicDeterminantNormOneRational K (r+1)) m Measure.count
      (ordinaryPeriodMeasure K r)) (hc : ∀ i, IsCompact (B i))
include hν hc

/-- Anti-genuineness kills every regular elliptic nonpower once its projected
conjugation support is contained in the window. -/
theorem KPTraceCoverData.elliptic_nonpower_zero (hrank : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (U : C_c(M, ℂ)) (hu : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε U)
    (x : X₀) (hx : IsRegularElliptic x) (hp : ¬ ∃ y : X₀, y ^ n = x) :
    ∀ᶠ i in l, coveringClassPeriod C U (B i) (ConjClasses.mk x) = 0 := by
  have hb := mt (C.good_iff_pow (by omega) h1 x).mp hp
  have hA := U.hasCompactSupport.image (hop).continuous
  filter_upwards [kpElliptic_conjugators hex x hx hA] with i hi
  refine coveringClassPeriod_bad_eq_zero C hν _ hx.1 hb U hu (hc i)
    (S := Z (R x)) rfl (fun t => ⟨1,fun g hg => ?_⟩)
  have ht : t.val⁻¹ * R x * t.val = R x := t.property
  refine iff_of_true (hi _ ?_) (hi g hg)
  rw [Subgroup.coe_one,one_pow,one_mul,mul_inv_rev,mul_assoc g⁻¹,mul_assoc g⁻¹,
    ← mul_assoc (t.val⁻¹ * R x),ht,← mul_assoc]
  exact hg

variable [l.IsCountablyGenerated] [l.NeBot]

/-- For a regular elliptic class the ordinary period stabilizes at its full
geometric term, for any compatible centralizer measures. -/
theorem kpElliptic_period_stable (F : C_c(↥N, ℂ)) (x : X₀) (hx : IsRegularElliptic x)
    (d : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) m) :
    ∀ᶠ i in l, O F (B i) (ConjClasses.mk x) = d.term F := by
  have ht : ∀ᶠ i in l, O F (B i) (ConjClasses.mk x) = O F Set.univ (ConjClasses.mk x) := by
    filter_upwards [kpElliptic_conjugators hex x hx F.hasCompactSupport] with i hi
    unfold rationalClassPeriod
    rw [setIntegral_univ]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    unfold rationalClassKernel
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro y
    by_contra hy
    obtain ⟨u,hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp y.property.symm)
    have hm : R u⁻¹ ∈ Δ := by rw [← kpTraceNormOneEmbedding_range]; exact ⟨_,rfl⟩
    have hg := hi (R u⁻¹ * z.out) (by
      rw [mul_inv_rev, map_inv, inv_inv, mul_assoc z.out⁻¹, mul_assoc z.out⁻¹,
        ← mul_assoc (R u * R x), ← map_mul, ← map_inv, ← map_mul,hu,← mul_assoc]
      exact subset_tsupport F hy)
    exact hz (((LeftCosetSpace.mk_subgroup_mul Δ ⟨_,hm⟩ z.out).trans (Quotient.out_eq z)) ▸ hg)
  have he (z : Y) : ∀ᶠ i in l, z ∈ B i := by
    obtain ⟨g,rfl⟩ := Quotient.exists_rep z
    exact (hex {g} isCompact_singleton).mono (fun _ hi => hi g rfl)
  have hlim := tendsto_rationalClassPeriod kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range hν hc he F x
    (adelicRegularCentralizerCompactQuotient K (r+1) x hx.2 hx.1)
    (isClosed_normOneRationalConjugacyOrbit K (r+1) hr x hx.1 (R x) rfl) d
  exact ht.mono fun _ hi => hi.trans (tendsto_nhds_unique (tendsto_const_nhds) (hlim.congr' ht))

end Langlands.KazhdanPatterson
