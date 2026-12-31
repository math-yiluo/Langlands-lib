import Langlands.Covering.KazhdanPatterson.KPEllipticCutoff

/-! # Regular elliptic comparison on common windows -/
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
local notation "R" => kpTraceNormOneEmbedding K (r+1)
local notation "X₀" => RationalGL K (r+1)
open NormalizedTwoCocycle.Extension (inl projection)
local notation "ν₀" => ordinaryPeriodMeasure K r
local notation "O" => rationalClassPeriod Δ R ν₀
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
    {ι : Type*} {l : Filter ι}
    {B : ι → Set (LeftQuotient (adelicDeterminantNormOneRational K (r+1)))}
    (hex : ∀ A : Set (↥(AdelicGL.determinantNormOne K (r+1))), IsCompact A →
      ∀ᶠ i in l, ∀ g ∈ A, leftQuotientMap (adelicDeterminantNormOneRational K (r+1)) g ∈ B i)
variable [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    {m : Measure (AdelicGL.determinantNormOne K (r+1))} [m.IsHaarMeasure] [m.IsMulRightInvariant]
attribute [local instance] BaseChange.leftQuotientMeasurableSpace

/-- Sum the ordinary orbital integrals over the scalar root translates of the
argument. They share the same orbit quotient and measure. -/
def kpRootOrbitalSum (n : ℕ) (F : C_c(↥N, ℂ)) (x : X₀)
    (d : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) m) : ℂ :=
  ∑' a : rootsOfUnity n K, orbitalIntegral (R x) d.orbital (kpRationalScalarTest a.val F)

variable (hν : IsCompatible (adelicDeterminantNormOneRational K (r+1)) m Measure.count
      (ordinaryPeriodMeasure K r)) (hc : ∀ i, IsCompact (B i))
    [l.IsCountablyGenerated] [l.NeBot]
include hex hν hc

/-- For one elliptic power class, the ordinary and covering periods stabilize
with the same centralizer covolume. -/
theorem KPTraceCoverData.elliptic_power_period (F : C_c(↥N, ℂ)) (U : C_c(M, ℂ))
    (x : X₀) (hx : IsRegularElliptic x) (hp : IsRegularSemisimple (x ^ n))
    (d : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) m) (α β : ℂ)
    (h : α * kpRootOrbitalSum n F x d = β * orbitalIntegral (R x) d.orbital
      (powerOrbitExtension C x hp U)) :
    ∀ᶠ i in l, ∑' a : rootsOfUnity n K, α * O F (B i) (ConjClasses.mk (scalar a.val * x)) =
      β * coveringClassPeriod C U (B i) (ConjClasses.mk (x ^ n)) := by
  have ht := eventually_all.mpr fun a : rootsOfUnity n K =>
    kpElliptic_period_stable hex hν hc (kpRationalScalarTest a.val F) x hx d
  filter_upwards [ht, kpElliptic_period_stable hex hν hc (powerOrbitExtension C x hp U) x hx d]
    with i hi hi'
  have he : coveringClassPeriod C U (B i) (ConjClasses.mk (x ^ n)) =
      d.term (powerOrbitExtension C x hp U) :=
    (coveringClassPeriod_eq_ordinary C x hp U (B i)).trans hi'
  simp only [kpRationalScalarTest.period, hi, he, TwistedGeometricMeasures.term, tsum_mul_left]
  rw [mul_left_comm α, mul_left_comm β]
  exact congrArg (fun z : ℂ => ((d.rational Set.univ).toReal : ℂ) * z) h

/-- Compare the regular elliptic parts of the finite period sums. The only
orbital matching needed is a sum over scalar roots of unity. -/
theorem KPTraceCoverData.elliptic_period_comparison (hrank : 0 < r)
    (h1 : KPMezoAssumptionOne n (r+1) c) (F : C_c(↥N, ℂ)) (U : C_c(M, ℂ))
    (hu : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε U)
    (hf : (rationalClassSupport R F).Finite) (α β : ℂ)
    (hm : ∀ (x : X₀), IsRegularElliptic x → ∀ (hp : IsRegularSemisimple (x ^ n))
      (d : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) m),
      α * kpRootOrbitalSum n F x d = β * orbitalIntegral (R x) d.orbital
        (powerOrbitExtension C x hp U)) :
    ∀ᶠ i in l, (∑ t ∈ hf.toFinset with IsKPEllipticClass t, α * O F (B i) t) =
      ∑ t ∈ coveringClasses C U with IsKPEllipticClass t, β * coveringClassPeriod C U (B i) t := by
  refine kpEventually_sum_elliptic (Nat.succ_pos r) hζ h1 hf.toFinset (coveringClasses C U)
    (fun i t => α * O F (B i) t) (fun i t => β * coveringClassPeriod C U (B i) t) ?_ ?_ ?_ ?_
  · intro i t ht
    have h : t ∉ rationalClassSupport R F := fun h => ht (hf.mem_toFinset.mpr h)
    simp only [rationalClassPeriod, rationalClassKernel_eq_zero Δ R F h, integral_zero, mul_zero]
  · intro i t ht
    have h := fun h => ht ((finite_coverClassSupport C U).mem_toFinset.mpr h)
    apply mul_eq_zero_of_right
    unfold coveringClassPeriod projectedClassPeriod
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards with z
    unfold projectedClassKernel
    refine (tsum_congr fun y => ?_).trans tsum_zero
    exact of_not_not fun hn => h ⟨y.val,y.property,_,hn⟩
  · intro y hy hp
    filter_upwards [C.elliptic_nonpower_zero hex hν hc hrank h1 U hu y hy hp] with i hi
    rw [hi,mul_zero]
  · intro x hx
    have hp := ((kpElliptic_power_iff (Nat.succ_pos r) hζ h1 x).mpr hx).1
    obtain ⟨d⟩ := kpTrace_linear_measures m x hx.1
    exact C.elliptic_power_period hex hν hc F U x hx hp d α β (hm x hx hp d)

end Langlands.KazhdanPatterson
