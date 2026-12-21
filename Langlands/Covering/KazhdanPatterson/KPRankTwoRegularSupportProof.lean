import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularSupportStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularApproximationProof
import Langlands.Covering.KazhdanPatterson.KPArchRegularSplitProof
import Langlands.Covering.KazhdanPatterson.KPTraceTameFixed
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.Covering.KazhdanPatterson.KPJointFullSupport

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory BaseChange JacquetLanglands KPArchRadial RankTwoMoments
open TraceFormula AdelicBlockDeterminantCharacter
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal Classical CompactlySupported
attribute [local instance] trivialCoefficientAction
open private rootWeyl_zero from Langlands.Covering.KazhdanPatterson.KPArchRegularApproximationProof
open private splitScalar_is_scalar from Langlands.Covering.KazhdanPatterson.KPArchRegularSplitProof

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "I" => NumberField.InfinitePlace K
local notation "R" => AdelicGL.rational K 2
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)
local notation "D" => C.datum
local notation "Γ" => kpPureArchimedeanSubgroup D
local notation "E" => (D).cocycle.Extension
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "d" => kpTraceCoverSplit D C.levels C.proj hr (fun b => Subtype.ext b.property)

private theorem descend_regular (v : I) (t : ℝ≥0ˣ) (x : RationalGL K 2)
    (g : AdelicGL K 2) (m : ℕ)
    (h : IsRegularSemisimple ((splitScalar v t * kpAdelicGLEval 2 (.inr v)
      (g⁻¹ * R x * g)) ^ m)) : IsRegularSemisimple (x ^ m) := by
  obtain ⟨a,ha⟩ := splitScalar_is_scalar v t
  let e := kpAdelicGLEval 2 (.inr v)
  have hc : Commute (GeneralLinear.scalar a) (e (g⁻¹ * R x * g)) :=
    Matrix.GeneralLinearGroup.scalar_commute _ _
  have he : (g⁻¹ * R x * g) ^ m = g⁻¹ * R x ^ m * g := by
    simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := R x) (i := m))
  change IsRegularSemisimple ((splitScalar v t * e (g⁻¹ * R x * g)) ^ m) at h
  rw [ha, hc.mul_pow, ← map_pow, ← map_pow e, he, ← map_pow R] at h
  have h' := isRegularSemisimple_scalar_mul h (a ^ m)⁻¹
  rw [map_inv, inv_mul_cancel_left, map_mul, map_mul, map_inv, isRegularSemisimple_conj_iff] at h'
  dsimp only [e] at h'
  rw [kpAdelicGLEval_rational] at h'
  change ((x ^ m).val.map (algebraMap K (placeCompletion K (.inr v)))).charpoly.Separable at h'
  rwa [Matrix.charpoly_map, Polynomial.separable_map] at h'

private theorem split_nonzero {Y M : Type*} [Group Y] [TopologicalSpace Y]
    [Group M] [TopologicalSpace M] [MeasurableSpace ℝ≥0ˣ]
    {e : Y ≃ₜ* ℝ≥0ˣ × M} {α : Measure ℝ≥0ˣ} {c : ℂ} {k : Y → ℂ} {g : M}
    (h : kpTraceNormalizedSplit e α c k g ≠ 0) : ∃ t, k (e.symm (t,g)) ≠ 0 := by
  by_contra! hz
  apply h
  simp only [kpTraceNormalizedSplit, kpTraceSplitAverage, hz, mul_zero, integral_zero]

private theorem regular_ordinary (b : Γ → ℂ)
    (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
    (x : RationalGL K 2) (g : H) (t : ℝ≥0ˣ)
    (h : kpJointFullLinearTest (kpArchRegularPullback C b ∘ (jointCoordinates K).symm) f
      (kpTraceNormSplit hr (t,g⁻¹ * kpTraceNormOneEmbedding K 2 x * g)) ≠ 0) :
    IsRegularSemisimple (x ^ n) := by
  have he : jointCoordinates K = infiniteCoordinates K 2 := by
    apply ContinuousMulEquiv.ext
    intro u
    funext v
    apply Units.ext
    ext i j
    rfl
  rw [kpJointFullLinearTest_split, kpJointLinearTest, splitTranslate, Function.comp_apply, he] at h
  let y := fun v : I => splitScalar v t * kpAdelicGLEval 2 (.inr v) (g.val⁻¹ * R x * g.val)
  let a := (infiniteCoordinates K 2).symm y
  have hW : kpArchRootWeyl (a ^ n) ≠ 0 := by
    have ha : kpArchRegularPullback C b a ≠ 0 := (mul_ne_zero_iff.mp h).1
    intro hz
    apply ha
    rw [kpArchRegularPullback, hz, zero_div, zero_mul]
  have hreg : ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 (a ^ n) v) :=
    of_not_not (fun hn => hW (rootWeyl_zero _ hn))
  let v : I := Classical.arbitrary _
  have hv := hreg v
  rw [map_pow, Pi.pow_apply, show infiniteCoordinates K 2 a = y from
    (infiniteCoordinates K 2).apply_symm_apply _] at hv
  exact descend_regular v t x g.val n hv

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

private theorem regular_projection (b : Γ → ℂ) (k : E → ℂ)
    (hb : ∀ u ∈ tsupport b, ∀ v, IsRegularSemisimple
      (infiniteCoordinates K 2 (kpPureArchimedeanProjection D u) v))
    (hs : ∀ (u : Γ) (y : kpFiniteAdelicCover D), k (u.val * y.val) ≠ 0 → b u ≠ 0)
    (w : E) (hw : k w ≠ 0) (v : I) :
    IsRegularSemisimple (kpAdelicGLEval 2 (.inr v) (p w)) := by
  obtain ⟨⟨u,y⟩,hu⟩ := (coverAssembly D C.levels C.proj).onto w
  rw [coverAssembly_apply] at hu
  rw [← hu] at hw ⊢
  rw [map_mul, map_mul, ← ofFinite_finiteProjection D y, finiteCoord_infinite, mul_one]
  have hv := hb u (subset_tsupport b (hs u y hw)) v
  exact hv

private theorem regular_cover (b : Γ → ℂ) (k : E → ℂ)
    (hb : ∀ u ∈ tsupport b, ∀ v, IsRegularSemisimple
      (infiniteCoordinates K 2 (kpPureArchimedeanProjection D u) v))
    (hs : ∀ (u : Γ) (y : kpFiniteAdelicCover D), k (u.val * y.val) ≠ 0 → b u ≠ 0)
    (x : RationalGL K 2) (g : E ⧸ kpSplitCentreLift D) (t : ℝ≥0ˣ)
    (h : k ((d).symm (t,g⁻¹ * q (C.rationalLift x) * g)) ≠ 0) : IsRegularSemisimple x := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
  obtain ⟨z,_,hz,hd⟩ := exists_kpJointSplitLift C
  let y := w⁻¹ * C.rationalLift x * w
  have hrx : p (C.rationalLift x) = R x :=
    WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
      C.s C.hs C.hcoeff C.hTor x
  have hy : p y = (p w)⁻¹ * R x * p w := by
    dsimp only [y]
    rw [map_mul, map_mul, map_inv, hrx]
  have hn : determinantNorm K 2 (p y) = 1 := by
    rw [hy, map_mul, map_mul, map_inv, determinantNorm_rational, mul_one, inv_mul_cancel]
  have he : (d).symm (t,(q w)⁻¹ * q (C.rationalLift x) * q w) = (z t).val * y := by
    apply (d).injective
    rw [ContinuousMulEquiv.apply_symm_apply, map_mul, hd, kpTraceCoverSplit_apply, hn]
    dsimp only [y]
    rw [map_mul, map_mul, map_inv, Prod.mk_mul_mk, mul_one, one_mul]
  rw [he] at h
  let v : I := Classical.arbitrary _
  have hv := regular_projection C b k hb hs _ h v
  rw [map_mul, hy, map_mul (kpAdelicGLEval 2 (.inr v)),
    kpAdelicGLEval_kpNumberFieldAdelicProjection, hz] at hv
  simpa only [pow_one] using descend_regular v t x (p w) 1 (by rw [pow_one]; exact hv)

private theorem split_anti [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (k : E → ℂ)
    (hk : ∀ a y, k (inl (D).cocycle a * y) = (C.ε.val a : ℂ)⁻¹ * k y) :
    kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε (kpTraceNormalizedSplit d α (n : ℂ) k) := by
  intro a g
  have he : (d (inl (D).cocycle a)).2 = q (inl (D).cocycle a) := by rw [kpTraceCoverSplit_apply]
  rw [MonoidHom.comp_apply, ← he, kpTraceNormalizedSplit_translate, Units.val_inv_eq_inv_val]
  unfold kpTraceNormalizedSplit kpTraceSplitAverage
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by dsimp only; rw [hk, mul_left_comm]

/-- Regularity on rational classes follows from a single infinite component
of a nonzero integrand in the split average. -/
theorem kpRankTwoRegularSupport : KPRankTwoRegularSupportStatement := by
  intro K _ _ n _ hζ C Γ₀ p₀ hr₀ d₀ _ _ α _ b k f hb hk hs a F U hF hU
  refine ⟨?_,?_,?_⟩
  · intro c hc
    obtain ⟨x,rfl,g,hg⟩ := (finite_ordinaryClassSupport K F).mem_toFinset.mp hc
    rw [hF] at hg
    obtain ⟨t,ht⟩ := split_nonzero hg
    exact ⟨x ^ n, regular_ordinary C b f x g t ht, rfl⟩
  · intro c hc
    obtain ⟨x,rfl,g,hg⟩ := (finite_coverClassSupport C U).mem_toFinset.mp hc
    rw [hU] at hg
    obtain ⟨t,ht⟩ := split_nonzero hg
    exact ⟨x, regular_cover C b k hb hs x g t ht, rfl⟩
  · rw [hU]
    exact split_anti C α k hk

end Langlands.KazhdanPatterson
