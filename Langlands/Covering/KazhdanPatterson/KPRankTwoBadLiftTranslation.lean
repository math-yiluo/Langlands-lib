import Langlands.Covering.KazhdanPatterson.KPRankTwoCutoffPeriodVanishing
import Langlands.Covering.KazhdanPatterson.KPRankTwoCoverClassPeriod
import Langlands.Covering.KazhdanPatterson.KPTraceCoverSupport

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson.RankTwoMoments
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
local notation "σ" => C.rationalLift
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
local notation "τ" => (q).comp σ
local notation "R" => kpTraceNormOneEmbedding K (r+1)
local notation "X₀" => RationalGL K (r+1)
local notation "Z" => twistedCentralizer (MonoidHom.id _)
local notation "d" => kpTraceCoverSplit D C.levels C.proj hr (fun b => Subtype.ext b.property)
local notation "P" => kpNumberFieldAdelicProjection D
open NormalizedTwoCocycle.Extension (inl projection)
open scoped commutatorElement

/-- The covering test of a rational conjugate, parametrized by the ordinary conjugator. -/
def coverConjugatorTest (x : X₀) (u : M → ℂ) : N → ℂ :=
  u ∘ liftedConjugate p (hop).surjective (τ x)

theorem periodProjection_ker_pow (z : M) (hz : z ∈ (p).ker) : z ^ n = 1 := by
  let a := (d).symm (1,z)
  have ha : d a = (1,z) := (d).apply_symm_apply _
  rw [kpTraceCoverSplit_apply] at ha
  have hq : q a = z := congrArg Prod.snd ha
  have hn : P a ∈ N := congrArg Prod.fst ha
  have hker : P a = 1 := by
    rw [← kpSplitCentreQuotientProjection_val_of_normOne D hr a hn,hq,MonoidHom.mem_ker.mp hz]
    rfl
  rw [← hq, ← map_pow,kpNumberFieldAdelicProjection_ker_pow D (fun b => Subtype.ext b.property) a hker,
    map_one]

theorem coverConjugatorTest_pow (x : X₀) (u : M → ℂ) (y : Z (R x)) (g : N) :
    coverConjugatorTest C x u (y.val ^ n * g) = coverConjugatorTest C x u g := by
  obtain ⟨b,hb⟩ := (hop).surjective y.val
  have hm : ⁅b,τ x⁆ ∈ (p).ker := by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute,hb,
      coverRational_projection]
    exact (show ∀ b ∈ Z (R x), Commute b (R x) from by
      rw [twistedCentralizer_id]; exact fun _ h => Subgroup.mem_centralizer_singleton_iff.mp h) _ y.property
  have hcomm := pow_mul_eq_mul_pow_of_commutator_mem_center n (C.periodProjection_central hm)
    (periodProjection_ker_pow C _ hm)
  change u (liftedConjugate p (hop).surjective (τ x) (y.val ^ n * g)) = _
  rw [← hb, ← map_pow,liftedConjugate_mul _ C.periodProjection_central,
    mul_assoc, ← hcomm,inv_mul_cancel_left]
  rfl

/-- A bad lift yields a nontrivial translation factor, unchanged by multiplying
the translating element on the left by any centralizer $n$th power. -/
theorem exists_badLiftTranslation (x : X₀) (hbad : ¬ IsGoodCoverElement P (σ x))
    (u : M → ℂ) (hu : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε u) :
    ∃ t : Z (R x), ∃ w : ℂ, w ≠ 1 ∧ ∀ (y : Z (R x)) (g : N),
      coverConjugatorTest C x u ((y.val ^ n * t.val) * g) = w * coverConjugatorTest C x u g := by
  have hbad' : ¬ IsGoodCoverElement (projection (D).cocycle) (σ x) := by
    intro h
    apply hbad
    intro y hy
    apply h y
    exact Commute.of_map (kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)).toMulEquiv.injective hy
  obtain ⟨b,a,ha,hb⟩ := exists_conj_eq_inl_mul_of_not_good (D).cocycle (σ x) hbad'
  let z := q (inl (D).cocycle a)
  have hz : p z = 1 := by
    have he := kpNumberFieldAdelicProjection_inl D a
    have hn : P (inl (D).cocycle a) ∈ N := he.symm ▸ (N).one_mem
    exact Subtype.ext ((kpSplitCentreQuotientProjection_val_of_normOne D hr _ hn).trans he)
  have hq : (q b)⁻¹ * τ x * q b = z * τ x := by
    simpa only [z,MonoidHom.comp_apply,map_mul,map_inv] using congrArg (q) hb
  have hp : p (q b) ∈ Z (R x) := by
    change (p (q b))⁻¹ * R x * p (q b) = R x
    rw [← coverRational_projection C,← map_inv,← map_mul,← map_mul,hq,map_mul,hz,one_mul]
  refine ⟨⟨_,hp⟩,((C.ε.val a⁻¹ : ℂˣ) : ℂ),?_,?_⟩
  · intro he
    have he' : C.ε.val a⁻¹ = C.ε.val 1 := Units.ext (by simpa using he)
    exact ha (by simpa using C.ε.property he')
  intro y g
  rw [mul_assoc,coverConjugatorTest_pow]
  have hcent := C.periodProjection_central (MonoidHom.mem_ker.mpr hz)
  change u (liftedConjugate p (hop).surjective (τ x) (p (q b) * g)) = _
  rw [liftedConjugate_mul _ C.periodProjection_central,hq]
  obtain ⟨k,rfl⟩ := (hop).surjective g
  unfold coverConjugatorTest
  simp only [Function.comp_apply,liftedConjugate_mk _ C.periodProjection_central]
  rw [← mul_assoc,Subgroup.mem_center_iff.mp hcent k⁻¹,mul_assoc,mul_assoc,map_inv]
  simpa only [z,MonoidHom.comp_apply,mul_assoc] using hu a (k⁻¹ * τ x * k)

variable [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    {μN : Measure (AdelicGL.determinantNormOne K (r+1))} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]

/-- For a bad regular lift, it suffices that each ordinary centralizer element
can be adjusted by an $n$th power to preserve the window on the projected support. -/
theorem coveringClassPeriod_bad_eq_zero
    (hν : IsCompatible Δ μN Measure.count (ordinaryPeriodMeasure K r))
    (x : X₀) (hx : IsRegularSemisimple x) (hbad : ¬ IsGoodCoverElement P (σ x))
    (u : C_c(M, ℂ)) (hu : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε u)
    {B : Set Y} (hB : IsCompact B) {S : Subgroup N} (hS : Z (R x) = S)
    (hw : ∀ t : S, ∃ y : S, ∀ g : N, g⁻¹ * R x * g ∈ (p) '' tsupport u →
      (leftQuotientMap Δ ((y.val ^ n * t.val) * g) ∈ B ↔ leftQuotientMap Δ g ∈ B)) :
    coveringClassPeriod C u B (ConjClasses.mk x) = 0 := by
  subst S
  obtain ⟨t,w,hw',he⟩ := exists_badLiftTranslation C x hbad u hu
  obtain ⟨y,hy⟩ := hw t
  have hd := SetLike.isDiscrete_iff_discreteTopology.mpr (kpTraceNormOneRational_discrete K (r+1))
  refine projectedClassPeriod_zero_of_translation («Z» := Z (R x)) hop C.periodProjection_central
    kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range (coverRational_projection C)
    hd hν x (fun _ => Iff.rfl) u hB (a := y.val ^ n * t.val) ?_ hw' (he y) hy
  intro l
  have hc (z : N) (hz : z ∈ Z (R x)) : Commute z.val (AdelicGL.rational K (r+1) x) := by
    rw [twistedCentralizer_id,Subgroup.mem_centralizer_singleton_iff] at hz
    exact (show Commute z (R x) from hz).map (N).subtype
  exact Subtype.ext (adelicGL_commute_of_regular_rational_centralizer K (r+1) hx
    (hc _ ((Z (R x)).mul_mem ((Z (R x)).pow_mem y.property n) t.property)) (hc _ l.property.2)).eq

end Langlands.KazhdanPatterson.RankTwoMoments
